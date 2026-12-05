import QueryPairPhysical
import QueryPriorNet
namespace QueryDiscount.PairCertificate
open Finset Cert
open scoped BigOperators
noncomputable section

def lawModel (p : Law (Fin 4)) : Model (Fin 4) (Fin 4) (Fin 3) :=
  ⟨p.p,p.nn,eqProbe,fun x y => decide (result x=y)⟩
def mprice (p : Law (Fin 4)) (z : ℝ) (T : Tree (Fin 4) (Fin 3)) :=
  ∑x,p.p x*z^T.depth eqProbe x
def exMass (p : Law (Fin 4)) := p.p 2+p.p 3
def risk {n : ℕ} (p : Law (Fin 4)) (T : Tree (Fin n×Fin 4) (Fin n→Fin 3)) :=
  ∑x : Fin n→Fin 4,(∏i,p.p (x i))*
    if T.output (copies (lawModel p) (Fin n)).test x=(fun i => result (x i)) then (0:ℝ) else 1

theorem one_prices (p : Law (Fin 4)) :
    0≤exMass p ∧ exMass p≤1 ∧
    (∃a,mprice p z (ordinaryTree a)≤ordinary (exMass p)) ∧
    ∃a,mprice p r (exceptionalTree a)≤exceptional (exMass p) := by
  have H := p.norm
  simp [Fin.sum_univ_succ] at H
  have p0 := p.nn 0
  have p1 := p.nn 1
  have p2 := p.nn 2
  have p3 := p.nn 3
  have depths (i : Fin 4) :
      (ordinaryTree false).depth eqProbe i=![1,2,3,3] i ∧
      (ordinaryTree true).depth eqProbe i=![2,1,3,3] i ∧
      (exceptionalTree false).depth eqProbe i=![2,2,1,2] i ∧
      (exceptionalTree true).depth eqProbe i=![2,2,2,1] i := by fin_cases i <;> decide
  refine ⟨add_nonneg p2 p3,by unfold exMass;linarith,?_,?_⟩
  · have eq : mprice p z (ordinaryTree false)+mprice p z (ordinaryTree true)=2*ordinary (exMass p) := by
      simp only [mprice,fun i => (depths i).1,fun i => (depths i).2.1]
      simp [Fin.sum_univ_succ,ordinary,exMass,z]
      linarith
    by_cases h : mprice p z (ordinaryTree false)≤ordinary (exMass p)
    · exact ⟨false,h⟩
    · exact ⟨true,by linarith⟩
  · have eq : mprice p r (exceptionalTree false)+mprice p r (exceptionalTree true)=2*exceptional (exMass p) := by
      simp only [mprice,fun i => (depths i).2.2.1,fun i => (depths i).2.2.2]
      simp [Fin.sum_univ_succ,exceptional,exMass,r]
      linarith
    by_cases h : mprice p r (exceptionalTree false)≤exceptional (exMass p)
    · exact ⟨false,h⟩
    · exact ⟨true,by linarith⟩

theorem cutoff (p : Law (Fin 4)) (n : ℕ) {t z : ℝ} (tp : 0≤t) (zp : 1≤z)
    (T : Tree (Fin 4) (Fin 3)) (ex : ∀x,T.output eqProbe x=result x) :
    ∃A : Tree (Fin n×Fin 4) (Fin n→Fin 3),
      (∀x,A.depth (copies (lawModel p) (Fin n)).test x≤⌊t*n⌋₊) ∧
      risk p A ≤ Real.exp (-(t*n)*Real.log z)*(mprice p z T)^n := by
  classical
  let M := lawModel p
  let F := separate n (fun _ => T)
  let A := F.cut (fun _ => 0) ⌊t*n⌋₊
  let Z := Real.exp (-(t*n)*Real.log z)
  have ep : 0≤Z := Real.exp_nonneg _
  have zz : 0<z := by linarith
  have costs (x : Fin n→Fin 4) :
      F.depth (copies M (Fin n)).test x=∑i,T.depth eqProbe (x i) := separate_depth M n _ x
  have charge (x : Fin n→Fin 4) : (if A.output (copies M (Fin n)).test x=(fun i => result (x i))
      then (0:ℝ) else 1) ≤ Z*z^(∑i,T.depth eqProbe (x i)) := by
    by_cases small : F.depth (copies M (Fin n)).test x≤⌊t*n⌋₊
    · have h := cut_output (copies M (Fin n)).test (fun _ => 0) ⌊t*n⌋₊ F x small
      change A.output (copies M (Fin n)).test x=F.output (copies M (Fin n)).test x at h
      rw [h,separate_output M]
      have o : (fun i => T.output M.test (x i))=(fun i => result (x i)) := funext (fun i => ex _)
      rw [o,if_pos rfl];exact mul_nonneg ep (pow_nonneg zz.le _)
    · have missed : t*n < ((∑i,T.depth eqProbe (x i)):ℕ) := by
        rw [←costs];exact (Nat.floor_lt (mul_nonneg tp (Nat.cast_nonneg _))).mp (lt_of_not_ge small)
      have pr := mul_nonneg (sub_nonneg.mpr missed.le) (Real.log_nonneg zp)
      have price : 1≤Z*z^(∑i,T.depth eqProbe (x i)) := by
        dsimp [Z];rw [←Real.exp_log zz,←Real.exp_nat_mul,←Real.exp_add]
        simp only [Real.log_exp]
        apply Real.one_le_exp;linarith
      split <;> linarith
  refine ⟨A,fun x => cut_depth ..,?_⟩
  calc
    risk p A ≤ ∑x : Fin n→Fin 4,(∏i,p.p (x i))*(Z*z^(∑i,T.depth eqProbe (x i))) :=
      sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (charge x) (prod_nonneg (fun i _ => p.nn _)))
    _ = Z*∑x : Fin n→Fin 4,∏i,(p.p (x i)*z^T.depth eqProbe (x i)) := by
      rw [mul_sum];apply sum_congr rfl;intro x _;rw [prod_mul_distrib,prod_pow_eq_pow_sum];ring
    _ = _ := by
      have prod := prod_univ_sum (fun _ : Fin n => (univ:Finset (Fin 4)))
        (fun (_ : Fin n) (x : Fin 4) => p.p x*z^T.depth eqProbe x)
      change Z*_ = Z*(mprice p z T)^n
      congr 1;simpa [mprice] using prod.symm

theorem known (p : Law (Fin 4)) (n : ℕ) :
    ∃A : Tree (Fin n×Fin 4) (Fin n→Fin 3),
      (∀x,A.depth (copies (lawModel p) (Fin n)).test x≤⌊(9931/5000:ℝ)*n⌋₊) ∧
      risk p A≤Real.exp (-(489/10000:ℝ)*n) := by
  obtain ⟨ep,es,⟨a,ma⟩,b,mb⟩ := one_prices p
  let t : ℝ := 9931/5000
  have upper := known_price (exMass p) ep es
  have wp : 0≤wgt := by norm_num [wgt]
  have ws : 0≤1-wgt := by norm_num [wgt]
  have either : Real.log (ordinary (exMass p))-t*Real.log z ≤ -(489/10000:ℝ) ∨
      Real.log (exceptional (exMass p))-t*Real.log r ≤ -(489/10000:ℝ) := by
    by_contra! h
    have H := mul_lt_mul_of_pos_left h.1 (show 0<wgt by norm_num [wgt])
    have G := mul_lt_mul_of_pos_left h.2 (show 0<1-wgt by norm_num [wgt])
    dsimp [t,wgt] at *;linarith
  have solve (T : Tree (Fin 4) (Fin 3)) (z M : ℝ) (zp : 1≤z) (ex : ∀x,T.output eqProbe x=result x)
      (mp : 0<M) (m : mprice p z T≤M) (lp : Real.log M-t*Real.log z≤ -(489/10000:ℝ)) :
      ∃A : Tree (Fin n×Fin 4) (Fin n→Fin 3),
        (∀x,A.depth (copies (lawModel p) (Fin n)).test x≤⌊t*n⌋₊) ∧
        risk p A≤Real.exp (-(489/10000:ℝ)*n) := by
    obtain ⟨A,ok,h⟩ := cutoff p n (by norm_num [t]:0≤t) zp T ex
    have non : 0≤mprice p z T := sum_nonneg (fun x _ => mul_nonneg (p.nn x) (pow_nonneg (by linarith) _))
    refine ⟨A,ok,h.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ non m _) (Real.exp_nonneg _)).trans ?_)⟩
    rw [←Real.exp_log mp,←Real.exp_nat_mul,←Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right lp (Nat.cast_nonneg n)]
  rcases either with l|l
  · exact solve _ z _ (by norm_num [z]) (fun x => (scanners.1 a x).1)
      (by unfold ordinary z;nlinarith) ma l
  · exact solve _ r _ (by norm_num [r]) (fun x => (scanners.1 b x).2)
      (by unfold exceptional r;nlinarith) mb l
#print axioms known
end
end QueryDiscount.PairCertificate
