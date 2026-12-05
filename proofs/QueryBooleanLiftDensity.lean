import QueryBooleanLiftWorst
namespace QueryDiscount.BooleanLift
open Finset PairCertificate
open scoped BigOperators
noncomputable section

def contaminated (p : Cert.Law (Fin 4)) (d : ℝ) (dn : 0≤d) (du : d≤1) : Cert.Law (Fin 4×Bool) where
  p v := (if v.2 then 0 else (1-d)*p.p v.1)+d/8
  nn v := by split <;> nlinarith [mul_nonneg (sub_nonneg.mpr du) (p.nn v.1)]
  norm := by
    rw [Fintype.sum_prod_type];simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,zero_add]
    simp only [sum_add_distrib,←mul_sum,p.norm,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring

private theorem embed_sum {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq Y]
    (f : X→Y) (inj : Function.Injective f) (g : Y→ℝ) (non : ∀y,0≤g y) :
    (∑x,g (f x))≤∑y,g y := by
  rw [←sum_image (s:=univ) (g:=f) (f:=g) (by intro a _ b _ eq;exact inj eq)]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => non y)

theorem density (p : Cert.Law (Fin 4)) (d : ℝ) (dn : 0≤d) (du : d≤1)
    {n : ℕ} (T : Program n) (b : ℕ) (cap : ∀v,T.depth probe v≤b+n) :
    (d/8*(1-d)^n)*(∑x : Raw n,(∏i,p.p (x i))*wordLoss (rawSolver b T) x) ≤
      (16*n+1:ℝ)*(∑v : Bits n,(∏i,(contaminated p d dn du).p (v i))*loss T v) := by
  classical
  let mu := contaminated p d dn du
  let G (v : Bits n) := (∏i,mu.p (v i))*loss T v
  let q (x : Raw n) := ∏i,p.p (x i)
  let c := d/8*(1-d)^n
  have gnn (v) : 0≤G v := mul_nonneg (prod_nonneg (fun _ _ => mu.nn _)) (loss_nonneg ..)
  have cond (a : Fin 4) : (1-d)*p.p a≤mu.p (a,false) := by dsimp [mu,contaminated];linarith
  have p1 (a : Fin 4) : p.p a≤1 := (single_le_sum (s:=univ) (fun u _ => p.nn u) (mem_univ a)).trans_eq p.norm
  have small : 0≤1-d := sub_nonneg.mpr du
  have qnn (x) : 0≤q x := prod_nonneg (fun _ _ => p.nn _)
  have css : 0≤c := mul_nonneg (by positivity) (pow_nonneg small _)
  have factor (x : Raw n) : (∏i,(1-d)*p.p (x i))=(1-d)^n*q x := by rw [prod_mul_distrib];simp [q]
  have low (x : Raw n) : c*q x≤∏i,mu.p (plant x i) := by
    calc
      _ ≤ (1-d)^n*q x := by
        dsimp only [c];rw [mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg (pow_nonneg small n) (qnn x)) (by linarith)
      _ = _ := (factor x).symm
      _ ≤ _ := prod_le_prod₀ (fun i _ => mul_nonneg small (p.nn _)) (fun i _ => cond _)
  have sub (x : Raw n) (i : Fin n) (a : Fin 4) : c*q x≤∏j,mu.p (flip x i a j) := by
    let row (j : Fin n) := (if j=i then d/8 else 1)*((1-d)*p.p (x j))
    have each (j : Fin n) : row j≤mu.p (flip x i a j) := by
      by_cases h : j=i
      · subst j;simp [row,flip,mu,contaminated]
        nlinarith [mul_le_mul_of_nonneg_left (p1 (x i)) (by linarith : 0≤d/8),
          mul_nonneg (by positivity : 0≤d*d/8) (p.nn (x i))]
      · simpa [row,flip,Function.update_of_ne h,h,plant] using cond (x j)
    have D := prod_le_prod₀ (s:=univ) (f:=row) (g:=fun j => mu.p (flip x i a j))
      (fun j _ => mul_nonneg (by split <;> positivity) (mul_nonneg small (p.nn _))) (fun j _ => each j)
    have eq : (∏j,row j)=c*q x := by
      simp only [row,prod_mul_distrib,Fintype.prod_ite_eq',factor,c];ring
    exact eq ▸ D
  have pp := embed_sum (plant (n:=n)) (by intro x y eq;funext i;exact congrArg Prod.fst (congrFun eq i)) G gnn
  have neigh (i : Fin n) (a : Fin 4) : (∑x : Raw n,G (flip x i a))≤4*∑v,G v := by
    let f (x : Raw n) := (x i,flip x i a)
    have inj : Function.Injective f := by
      intro x y eq;funext j;by_cases h : j=i
      · subst j;exact congrArg Prod.fst eq
      · have e := congrArg Prod.fst (congrFun (congrArg Prod.snd eq) j)
        simpa [f,flip,Function.update_of_ne h,plant] using e
    simpa [f,Fintype.sum_prod_type] using embed_sum f inj (fun z => G z.2) (fun z => gnn z.2)
  change c*(∑x,q x*wordLoss (rawSolver b T) x)≤(16*n+1)*∑v,G v
  rw [mul_sum]
  calc
    _ ≤ ∑x : Raw n,(G (plant x)+∑i,∑a,G (flip x i a)) := by
      apply sum_le_sum;intro x _
      rw [←mul_assoc]
      apply (mul_le_mul_of_nonneg_left (compare T x b (cap _)) (mul_nonneg css (qnn x))).trans
      rw [mul_add,mul_sum]
      apply add_le_add (mul_le_mul_of_nonneg_right (low x) (loss_nonneg ..))
      apply sum_le_sum;intro i _;rw [mul_sum]
      exact sum_le_sum (fun a _ => mul_le_mul_of_nonneg_right (sub x i a) (loss_nonneg ..))
    _ ≤ _ := by
      rw [sum_add_distrib,sum_comm (f:=fun (x : Raw n) (i : Fin n) => ∑a,G (flip x i a))]
      simp_rw [sum_comm (f:=fun (x : Raw n) (a : Fin 4) => G (flip x _ a))]
      have upper := add_le_add pp (sum_le_sum (s:=univ) (fun (i : Fin n) _ =>
        sum_le_sum (s:=univ) (fun (a : Fin 4) _ => neigh i a)))
      apply upper.trans_eq
      simp;ring
#print axioms density
end
end QueryDiscount.BooleanLift
