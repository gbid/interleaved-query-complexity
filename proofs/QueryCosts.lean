import QueryConverse
import Mathlib.Analysis.SpecificLimits.Basic

namespace QueryDiscount
open Finset Filter MeasureTheory
open scoped BigOperators Topology
variable {X Q Z : Type}
def successMass (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) := ∑ x ∈ U,accepted M T x

theorem cost_charge (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) {b : ℝ} (hb : 0 ≤ b) :
    b * (successMass M U T - fastMass M U T b) ≤ expected M U T := by
  classical
  unfold successMass fastMass expected
  rw [←sum_sub_distrib,mul_sum]
  apply sum_le_sum;intro x _
  by_cases hv : M.valid x (T.output M.test x) = true
  · by_cases hd : (T.depth M.test x:ℝ) ≤ b
    · simp [accepted,fastValid,hv,hd];positivity [M.nonneg x]
    · simp only [accepted,fastValid,hv,true_and,hd,ite_false,ite_true,sub_zero]
      exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_left (le_of_not_ge hd) (M.nonneg x))
  · simp [accepted,fastValid,hv];positivity [M.nonneg x]

theorem capped (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) (b : ℝ)
    (bd : ∀ x ∈ U, (T.depth M.test x:ℝ) ≤ b) : successMass M U T = fastMass M U T b := by
  classical
  apply sum_congr rfl
  intro x hx;simp [accepted,fastValid,bd x hx]

def blocks (U : Finset X) (n : ℕ) := Fintype.piFinset (fun _ : Fin n => U)

variable [Fintype Q] [Fintype Z] [Nonempty Z]
theorem expected_lower (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    {t : ℝ} (pos : 0 ≤ t) (low : ∀ T : Tree Q Z, exactOn M U T → t < expected M U T) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) {Ω : Type} [MeasurableSpace Ω]
        (ν : Measure Ω) [IsProbabilityMeasure ν] (A : Ω → Tree (Fin n × Q) (Fin n → Z)),
      let cost := fun w => expected (copies M (Fin n)) (blocks U n) (A w)
      let succ := fun w => successMass (copies M (Fin n)) (blocks U n) (A w)
      Integrable cost ν → Integrable succ ν →
        t*n*((∫ w, succ w ∂ν) - ρ^n) ≤ ∫ w,cost w ∂ν := by
  obtain ⟨ρ,p,s,h⟩ := strong_converse M U norm t low
  refine ⟨ρ,p,s,?_⟩
  intro n Ω _ ν _ A cost succ ic is
  have bound (w : Ω) : t*n*(succ w-ρ^n) ≤ cost w := by
    have fast := h n (A w)
    have pt := cost_charge (copies M (Fin n)) (blocks U n) (A w) (b:=t*n) (by positivity)
    apply le_trans _ pt
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left fast _) (by positivity)
  have intg := integral_mono ((is.sub (integrable_const (ρ^n))).const_mul (t*n)) ic bound
  simpa only [integral_const_mul,Pi.sub_apply,integral_sub is (integrable_const _),integral_const,
    probReal_univ,one_smul] using intg

theorem budget_lower (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    (t : ℝ) (low : ∀ T : Tree Q Z, exactOn M U T → t < expected M U T) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) {Ω : Type} [MeasurableSpace Ω]
        (ν : Measure Ω) [IsProbabilityMeasure ν] (A : Ω → Tree (Fin n × Q) (Fin n → Z)),
      (∀ w,∀ x ∈ blocks U n, ((A w).depth (copies M (Fin n)).test x : ℝ) ≤ t*n) →
      let succ := fun w => successMass (copies M (Fin n)) (blocks U n) (A w)
      Integrable succ ν → ∫ w,succ w ∂ν ≤ ρ^n := by
  obtain ⟨ρ,p,s,h⟩ := strong_converse M U norm t low
  refine ⟨ρ,p,s,?_⟩
  intro n Ω _ ν _ A caps succ ig
  have le (w : Ω) : succ w ≤ ρ^n := by
    change successMass _ _ _ ≤ _
    rw [capped _ _ _ _ (caps w)]
    exact h n (A w)
  simpa using integral_mono ig (integrable_const (ρ^n)) le

#print axioms expected_lower
#print axioms budget_lower
end QueryDiscount
