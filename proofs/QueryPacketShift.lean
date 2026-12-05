import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

namespace QueryDiscount.PacketShift
open ProbabilityTheory MeasureTheory
open scoped NNReal

/-- An observation shifted by m is charged its literal Gaussian log-density
ratio under the shifted law. The zero-variance move is handled separately. -/
theorem gaussianCost (m : ℝ) (v : ℝ≥0) (vp : v≠0) :
    (∫ x,Real.log (gaussianPDFReal m v x/gaussianPDFReal 0 v x) ∂gaussianReal m v)=m^2/(2*v) := by
  by_cases z : m=0
  · subst m
    simp [div_self (gaussianPDFReal_pos 0 v _ vp).ne']
  have integrable : Integrable (fun x : ℝ => x) (gaussianReal m v) := by
    by_contra h
    exact z (integral_id_gaussianReal.symm.trans (integral_undef h))
  have vc : (v:ℝ)≠0 := by exact_mod_cast vp
  have formula (x : ℝ) : Real.log (gaussianPDFReal m v x/gaussianPDFReal 0 v x)=
        (m/v)*x-m^2/(2*v) := by
    rw [Real.log_div (gaussianPDFReal_pos m v x vp).ne' (gaussianPDFReal_pos 0 v x vp).ne']
    have a : (Real.sqrt (2*Real.pi*(v:ℝ)))⁻¹ ≠ 0 := by positivity
    simp only [gaussianPDFReal,Real.log_mul a (Real.exp_ne_zero _),Real.log_exp,sub_zero]
    field_simp
    ring
  simp_rw [formula]
  rw [integral_sub (integrable.const_mul _) (integrable_const _),integral_const_mul,integral_id_gaussianReal]
  simp
  field_simp
  ring

/-- The arithmetic of the predictable shifts is pathwise even when the
chosen packet and its variance depend on all preceding observations. -/
def take : ℝ→List ℝ→List (ℝ×ℝ)
  | _,[] => []
  | budget,v::vs =>
    let used := min budget v
    (used,v)::take (budget-used) vs

theorem usage (vs : List ℝ) (vp : ∀v∈vs,0≤v) (c : ℝ) (cp : 0≤c) :
    ((take c vs).map Prod.fst).sum=min c vs.sum := by
  induction vs generalizing c with
  | nil => simp [take,min_eq_right cp]
  | cons v vs ih =>
    have vz := vp v (by simp)
    have non : 0≤vs.sum := List.sum_nonneg (fun x hx => vp x (by simp [hx]))
    have small : 0≤c-min c v := sub_nonneg.mpr (min_le_left ..)
    simp only [take,List.map_cons,List.sum_cons,ih (fun x hx => vp x (by simp [hx])) _ small]
    rcases le_total c v with a|a
    · simp [min_eq_left a,min_eq_left (show c≤v+vs.sum by linarith),min_eq_left non]
    · rw [min_eq_right a]
      rcases le_total (c-v) vs.sum with k|k
      · rw [min_eq_left k,min_eq_left (by linarith : c≤v+vs.sum)];ring
      · rw [min_eq_right k,min_eq_right (by linarith : v+vs.sum≤c)]

theorem cost (vs : List ℝ) (vp : ∀v∈vs,0≤v) (c : ℝ) (cp : 0≤c) :
    ((take c vs).map (fun q => q.1^2/q.2)).sum≤((take c vs).map Prod.fst).sum := by
  induction vs generalizing c with
  | nil => simp [take]
  | cons v vs ih =>
    have v0 := vp v (by simp)
    have z := le_min cp v0
    have le := min_le_right c v
    have localBound : (min c v)^2/v≤min c v := by
      rcases v0.eq_or_lt with h|h
      · simp [←h,min_eq_right cp]
      · apply (div_le_iff₀ h).mpr
        nlinarith [mul_nonneg z (sub_nonneg.mpr le)]
    exact add_le_add localBound (ih (fun x hx => vp x (by simp [hx])) _ (sub_nonneg.mpr (min_le_left ..)))

theorem schedule (vs : List ℝ) (vp : ∀v∈vs,0≤v) {v₀ h : ℝ} (pos : 0<v₀) (full : v₀≤vs.sum) :
    ((take v₀ vs).map (fun q => h*q.1/v₀)).sum=h ∧
    ((take v₀ vs).map (fun q => (h*q.1/v₀)^2/(2*q.2))).sum≤h^2/(2*v₀) := by
  have total := usage vs vp v₀ pos.le
  rw [min_eq_left full] at total
  have bounded := cost vs vp v₀ pos.le
  rw [total] at bounded
  let qs := take v₀ vs
  have first : (qs.map (fun q => h*q.1/v₀)).sum=(h/v₀)*(qs.map Prod.fst).sum := by
    clear_value qs
    induction qs with | nil => simp | cons q qs ih => simp only [List.map_cons,List.sum_cons,ih];ring
  have second : (qs.map (fun q => (h*q.1/v₀)^2/(2*q.2))).sum=
      (h^2/(2*v₀^2))*(qs.map (fun q => q.1^2/q.2)).sum := by
    clear first
    clear_value qs
    induction qs with | nil => simp | cons q qs ih => simp only [List.map_cons,List.sum_cons,ih];ring
  change _ ∧ (qs.map _).sum≤_
  rw [first,total,div_mul_cancel₀ _ pos.ne',second]
  refine ⟨rfl,(mul_le_mul_of_nonneg_left bounded (by positivity : 0≤h^2/(2*v₀^2))).trans_eq ?_⟩
  field_simp

#print axioms gaussianCost
#print axioms usage
#print axioms cost
#print axioms schedule
end QueryDiscount.PacketShift
