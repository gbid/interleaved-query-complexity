import QueryBlockTilt
import QueryRiskMoment

namespace QueryDiscount.BlockPhysical
open Finset RiskMoment
open scoped BigOperators
variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z]

theorem centered (M : Model X Q Z) (A : Tree Q Z) (ex : Exact M univ A) (s b : ℝ) :
    (∑x,M.mass x * Real.exp (s*((A.depth M.test x:ℝ)-b)))
      = Real.exp (-(s*b))*score M (Real.exp s) univ A := by
  unfold score
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [ite_eq_left (ex x (mem_univ _)),←Real.exp_nat_mul,mul_left_comm,←Real.exp_add]
  congr 2;ring

/-- A one-row price bound gives an admissible positive change of law of any
physical exact block tree; each action in an adaptive block plan can choose its own law. -/
theorem response (M : Model X Q Z) (pos : ∀x,0<M.mass x) (total : ∑x,M.mass x=1)
    (solvable : ∃ T, Exact M univ T) {b r K : ℝ} (gap : b<r)
    (prices : ∀s:ℝ,0≤s → ∀T, Exact M univ T → Real.exp (s*r-K) ≤ score M (Real.exp s) univ T)
    {k : ℕ} (kp : 0<k) (T : Tree (Fin k × Q) (Fin k → Z)) (ex : Exact (copies M (Fin k)) univ T) :
    let P := copies M (Fin k)
    ∃q : (Fin k → X) → ℝ, (∀x,0<q x) ∧ (∑x,q x=1) ∧
      b*k ≤ ∑x,q x*(T.depth P.test x:ℝ) ∧ (∑x,q x*Real.log (q x/P.mass x)) ≤ K*k := by
  classical
  intro P
  have pp (x) : 0<P.mass x := by
    change 0<∏i,M.mass (x i)
    exact prod_pos (fun i _ => pos (x i))
  have norm : ∑x,P.mass x=1 := by
    change (∑x:Fin k→X,∏i,M.mass (x i))=1
    rw [←Fintype.prod_sum (fun _ : Fin k => M.mass)]
    simp [total]
  let d (x : Fin k → X) : ℝ := T.depth P.test x
  have bound (s : ℝ) (hs : 0≤s) : Real.exp (-(K*k)) ≤ ∑x,P.mass x*Real.exp (s*(d x-r*k)) := by
    obtain ⟨A,hA,_,_,_,lo⟩ := exact_moment_product M (Real.one_le_exp hs) solvable k
    have low := (pow_le_pow_left₀ (Real.exp_nonneg _) (prices s hs A hA) k).trans (lo T ex)
    rw [←Real.exp_nat_mul] at low
    change _≤∑x,P.mass x*Real.exp (s*((T.depth P.test x:ℝ)-r*k))
    rw [centered P T ex]
    have m := mul_le_mul_of_nonneg_left low (Real.exp_nonneg (-(s*(r*k))))
    rw [←Real.exp_add] at m
    convert m using 2;ring
  have strict : b*k < r*k := mul_lt_mul_of_pos_right gap (Nat.cast_pos.mpr kp)
  have lower (s : ℝ) (hs : 0≤s) : Real.exp (-(K*k)) ≤ ∑x,P.mass x*Real.exp (s*(d x-b*k)) := by
    exact (bound s hs).trans (sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) hs)) (pp x).le))
  apply BlockTilt.law P.mass d pp norm (b*k) (K*k) _ lower
  by_contra! h
  let s := (|K*k|+1)/(r*k-b*k)
  have den : 0<r*k-b*k := sub_pos.mpr strict
  have sp : 0≤s := div_nonneg (by positivity) den.le
  have ub := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right (h x) (r*k)) sp)) (pp x).le)
  change (∑x,P.mass x*Real.exp (s*(d x-r*k))) ≤ ∑x,P.mass x*Real.exp (s*(b*k-r*k)) at ub
  rw [←sum_mul,norm,one_mul] at ub
  have lim := Real.exp_le_exp.mp ((bound s sp).trans ub)
  have id : s*(r*k-b*k)=|K*k|+1 := div_mul_cancel₀ _ den.ne'
  linarith [le_abs_self (K*k)]

#print axioms response
end QueryDiscount.BlockPhysical
