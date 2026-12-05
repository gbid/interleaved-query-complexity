import QueryEndpoint
import QueryProduct
import Mathlib.MeasureTheory.Integral.Bochner.Set

namespace QueryDiscount
open Finset Filter MeasureTheory
open scoped BigOperators Topology
variable {X Q Z : Type}
def fastValid (M : Model X Q Z) (T : Tree Q Z) (b : ℝ) (x : X) : Prop :=
  M.valid x (T.output M.test x) = true ∧ (T.depth M.test x : ℝ) ≤ b

open Classical in
noncomputable def fastMass (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) (b : ℝ) :=
  ∑ x ∈ U, if fastValid M T b x then M.mass x else 0

theorem fast_score (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) (t : ℝ) (n : ℕ) {s : ℝ}
    (sp : 0 ≤ s) : fastMass M U T (t*n) ≤ Real.exp (s*t)^n * score M (Real.exp (-s)) U T := by
  classical
  unfold fastMass score
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  by_cases event : fastValid M T (t*n) x
  · rcases event with ⟨valid,budget⟩
    rw [if_pos (show fastValid M T (t*n) x from ⟨valid,budget⟩),if_pos valid]
    have expo : 0 ≤ (n:ℝ)*(s*t)+(T.depth M.test x:ℝ)*(-s) := by nlinarith
    have one : 1 ≤ Real.exp (s*t)^n * Real.exp (-s)^T.depth M.test x := by
      rw [←Real.exp_nat_mul,←Real.exp_nat_mul,←Real.exp_add]
      exact Real.one_le_exp expo
    nlinarith [mul_le_mul_of_nonneg_left one (M.nonneg x)]
  · rw [if_neg event]
    split <;> first | positivity [M.nonneg x] | simp

variable [Fintype Q] [Fintype Z] [Nonempty Z]
theorem strong_converse (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    (t : ℝ) (low : ∀ T : Tree Q Z, exactOn M U T → t < expected M U T) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ, ∀ T : Tree (Fin n × Q) (Fin n → Z),
      fastMass (copies M (Fin n)) (Fintype.piFinset (fun _ : Fin n => U)) T (t*n) ≤ ρ^n := by
  obtain ⟨s,hs,small⟩ := endpoint M U norm t low
  refine ⟨_,mul_nonneg (Real.exp_nonneg _) (value_nonneg _ _ _),small,?_⟩
  intro n T
  have ten := tensor_bound M (Real.exp_nonneg (-s)) (Real.exp_le_one_iff.mpr (by linarith)) T
    (fun _ : Fin n => U)
  rw [prod_const,card_univ,Fintype.card_fin] at ten
  rw [mul_pow]
  exact (fast_score _ _ _ _ _ hs.le).trans (mul_le_mul_of_nonneg_left ten (by positivity))

theorem average_coin {Ω : Type} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (M : Model X Q Z) (U : Finset X) (A : Ω → Tree Q Z) (b cap : ℝ)
    (events : ∀ x ∈ U, MeasurableSet {w | fastValid M (A w) b x})
    (bound : ∀ w, fastMass M U (A w) b ≤ cap) :
    ∑ x ∈ U, M.mass x * ν.real {w | fastValid M (A w) b x} ≤ cap := by
  classical
  let f (x : X) := {w | fastValid M (A w) b x}.indicator (fun _ : Ω => M.mass x)
  have intg (x : X) (hx : x∈U) : Integrable (f x) ν := (integrable_const _).indicator (events x hx)
  have ev (w : Ω) : ∑ x ∈ U,f x w ≤ cap := by simpa [f,fastMass,Set.indicator_apply] using bound w
  have le := integral_mono (integrable_finsetSum U intg) (integrable_const cap) ev
  rw [integral_finsetSum U intg,integral_const,probReal_univ,one_smul] at le
  apply le_trans _ le
  apply sum_le_sum;intro x hx
  simp [f,integral_indicator (events x hx),mul_comm]

theorem randomized_converse (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    (t : ℝ) (low : ∀ T : Tree Q Z, exactOn M U T → t < expected M U T) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ (n : ℕ) {Ω : Type} [MeasurableSpace Ω]
        (ν : Measure Ω) [IsProbabilityMeasure ν] (A : Ω → Tree (Fin n × Q) (Fin n → Z)),
      (∀ x ∈ Fintype.piFinset (fun _ : Fin n => U),
        MeasurableSet {w | fastValid (copies M (Fin n)) (A w) (t*n) x}) →
      ∑ x ∈ Fintype.piFinset (fun _ : Fin n => U),
          (∏ i, M.mass (x i)) * ν.real {w | fastValid (copies M (Fin n)) (A w) (t*n) x} ≤ ρ^n := by
  obtain ⟨ρ,p,s,h⟩ := strong_converse M U norm t low
  refine ⟨ρ,p,s,?_⟩
  intro n Ω _ ν _ A meas
  exact average_coin ν (copies M (Fin n)) _ A _ _ meas (fun w => h n (A w))

#print axioms strong_converse
#print axioms randomized_converse
end QueryDiscount
