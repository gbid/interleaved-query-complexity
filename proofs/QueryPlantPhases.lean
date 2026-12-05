import QueryPlantBoundary
import QueryReliabilityProject
namespace QueryDiscount.Plant
open Finset Filter
open scoped BigOperators Topology
theorem critical_mean (T : Tree Q Bool) (valid : ∀x,T.output test x=answer x) :
    12≤∑u : Cube (J 1),T.depth test (variant u none 0) := by
  let W := separate 1 (fun _ => T)
  let L := copies model (Fin 1)
  have out (x : Fin 1→X) : W.output L.test x=fun i => answer (x i) :=
    (separate_output model 1 _ x).trans (funext fun i => valid _)
  have all (u : Cube (J 1)) (j : J 1) : j∈hits grp bit W u := by
    by_contra miss
    have eq := congrFun (erase_replay W u j miss) j.1
    change W.output L.test (variant u (some j)) j.1=W.output L.test (variant u none) j.1 at eq
    simp only [out,answer_critical,answer_erased] at eq;contradiction
  let e := (encode grp bit W ∅).perm
  have point (u : Cube (J 1)) : charge u≤T.depth test (variant (e u) none 0) := by
    have h := cover_depth grp bit W ∅ ∅ u (fun j => Or.inr (all _ j))
    rw [plant_depth] at h
    change remaining ∅ ∅ u≤W.depth L.test (variant (e u) none) at h
    rw [show W.depth L.test (variant (e u) none)=_ from separate_depth model 1 _ _] at h
    simpa [charge,remaining,model] using h
  have z := sum_le_sum (s:=univ) (fun u _ => point u)
  rw [Equiv.sum_comp e (fun v => T.depth test (variant v none 0))] at z
  exact (by decide : 12=∑u : Cube (J 1),charge u) ▸ z
theorem positive_mean {δ : ℝ} (dp : 0<δ) (ds : δ<1) (T : Tree Q Bool)
    (correct : exactOn (prior (smooth δ) (fun x => (smooth_pos dp ds x).le)) univ T) :
    3*(1-δ)≤expected (prior (smooth δ) (fun x => (smooth_pos dp ds x).le)) univ T := by
  let p := smooth δ
  have valid (x) : T.output test x=answer x := by
    simpa [prior,reweight,model] using (correct x (mem_univ _) (smooth_pos dp ds x))
  let f (u : Cube (J 1)) := variant u none 0
  have inj : Function.Injective f := by
    intro u v eq;funext j;rcases j with ⟨i,b⟩;fin_cases i
    have same := congrFun eq (b,true)
    exact (variant_data u none (0,b) (by simp)).symm.trans (same.trans (variant_data v none (0,b) (by simp)))
  let a := (1-δ)/4
  have ap : 0≤a := by dsimp [a];linarith
  have mass (u : Cube (J 1)) : a≤p (f u) := by
    have ok := outside u none 0 (by simp)
    dsimp [p,f,a,smooth];rw [if_pos ok];linarith
  have cost : (∑u : Cube (J 1),a*(T.depth test (f u):ℝ))≤∑x,p x*(T.depth test x:ℝ) := sum_le_sum_of_injOn (s:=(univ:Finset (Cube (J 1)))) (t:=(univ:Finset X)) f inj.injOn
    (fun _ _ => mem_univ _) (fun u _ => mul_le_mul_of_nonneg_right (mass u) (Nat.cast_nonneg (T.depth test (f u))))
    (fun x _ _ => mul_nonneg (smooth_pos dp ds x).le (Nat.cast_nonneg (T.depth test x)))
  have count : (12:ℝ)≤∑u : Cube (J 1),(T.depth test (f u):ℝ) := by exact_mod_cast critical_mean T valid
  rw [←mul_sum] at cost
  change _≤∑x,p x*(T.depth test x:ℝ)
  exact (show 3*(1-δ)=a*12 by dsimp [a];ring).le.trans ((mul_le_mul_of_nonneg_left count ap).trans cost)
theorem low_budget {t : ℝ} (tp : 0≤t) (lt : t<3) :
    ∃ (p : X→ℝ) (pp : ∀x,0<p x),(∑x,p x)=1 ∧ ∃ρ : ℝ,0≤ρ ∧ ρ<1 ∧ ∀n,
      bestSuccess (prior p (fun x => (pp x).le)) t n≤ρ^n ∧ 1-ρ^n≤Cert.Ew model t n := by
  let δ := (3-t)/6
  have dp : 0<δ := by dsimp [δ];linarith
  have ds : δ<1 := by dsimp [δ];linarith
  let M := prior (smooth δ) (fun x => (smooth_pos dp ds x).le)
  have bound : t<3*(1-δ) := by dsimp [δ];linarith
  obtain ⟨ρ,rp,rs,all⟩ := strong_converse M univ (smooth_norm δ) t (fun T correct => bound.trans_le (positive_mean dp ds T correct))
  refine ⟨smooth δ,smooth_pos dp ds,smooth_norm δ,ρ,rp,rs,fun n => ?_⟩
  let L := copies M (Fin n)
  have tree (T : Tree (P n) (Fin n→Bool)) (fit : ∀x,(T.depth L.test x:ℝ)≤t*n) :
      successMass L (blocks univ n) T≤ρ^n := by
    rw [capped L _ T _ (fun x _ => fit x)];exact all n T
  have best : bestSuccess M t n≤ρ^n := by apply csSup_le (achieved_nonempty M false tp n);rintro u ⟨T,fit,rfl⟩;exact tree T fit
  refine ⟨best,?_⟩
  let b := ⌊t*n⌋₊
  let N := copies model (Fin n)
  have norm : (∑x,L.mass x)=1 := by change (∑x : Fin n→X,∏i,smooth δ (x i))=1;rw [←Fintype.prod_sum];simp [smooth_norm]
  apply Cert.weighted_game N b L.mass L.nonneg norm id
  intro T cap
  have fit (x) : (T.depth L.test x:ℝ)≤t*n := (Nat.cast_le.mpr (cap x)).trans (Nat.floor_le (mul_nonneg tp (Nat.cast_nonneg _)))
  have g := tree T fit
  simp_rw [mul_sub,mul_one,sum_sub_distrib,norm]
  apply sub_le_sub_left _ 1
  apply le_trans _ g
  simp only [successMass,blocks,Fintype.piFinset_univ]
  apply sum_le_sum;intro x _;unfold successAt accepted
  change _*(if L.valid x (T.output L.test x) then _ else _)≤_
  split <;> simp
#print axioms low_budget
theorem high_budget {t : ℝ} (hi : 4≤t) (n) : Cert.Ew model t n=0 := by
  have bound (u : Cube (J n)) : charge u≤⌊t*n⌋₊ := by
    have le (k : J n) : 1+(u k).toNat≤2 := by cases u k <;> decide
    have sum := sum_le_sum (s:=univ) (fun k _ => le k)
    simp only [sum_const,card_univ,J,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul] at sum
    apply Nat.le_floor
    have card : (charge u:ℝ)≤(n:ℝ)*2*2 := by exact_mod_cast sum
    nlinarith [mul_le_mul_of_nonneg_right hi (Nat.cast_nonneg (α:=ℝ) n)]
  have up := plant_upper n ⌊t*n⌋₊
  rw [tail] at up;simp only [not_lt.mpr (bound _),ite_false,sum_const_zero,zero_div] at up
  exact le_antisymm up (Cert.err_bounds _ _).1

theorem entropy_closed {q : ℝ} (qp : 0<q) :
    entropy q=2*((q/(1+q))*Real.log (2*q/(1+q))+(1/(1+q))*Real.log (2/(1+q))) := by
  have sp : 0<1+q := by linarith
  rw [entropy_base qp,base,hard_formula qp,total_formula,
    Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp,
    Real.log_div (by positivity) (by norm_num),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_div (by positivity) sp.ne',Real.log_mul (by norm_num) qp.ne',
    Real.log_div (by norm_num) sp.ne',show (8:ℝ)=2^3 by norm_num,Real.log_pow]
  unfold duration;field_simp;ring
#print axioms high_budget
#print axioms entropy_closed
end QueryDiscount.Plant
