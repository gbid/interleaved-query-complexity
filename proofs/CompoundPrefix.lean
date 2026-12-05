import Mathlib

namespace CompoundPrefix
open Finset

/-- Each prefix can retain whichever summand of the original fixed mixture
is larger. No common choice of sign across prefixes is needed. -/
theorem mixture_tail {I : Type*} (paths : Finset I)
    (plus minus geom nextPlus nextMinus : I → ℝ) (tail : ℝ)
    (ht : 0 ≤ tail) (hp : ∀ i ∈ paths, 0 ≤ plus i) (hm : ∀ i ∈ paths, 0 ≤ minus i)
    (ge : ∀ i ∈ paths, geom i ≤ max (plus i) (minus i))
    (cp : ∀ i ∈ paths, tail ≤ nextPlus i) (cm : ∀ i ∈ paths, tail ≤ nextMinus i) :
    (∑ i ∈ paths, geom i)*tail ≤
      ∑ i ∈ paths, (plus i*nextPlus i+minus i*nextMinus i) := by
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have g := mul_le_mul_of_nonneg_right (ge i hi) ht
  rcases le_total (plus i) (minus i) with h | h
  · rw [max_eq_right h] at g
    have := mul_le_mul_of_nonneg_left (cm i hi) (hm i hi)
    have := mul_nonneg (hp i hi) (ht.trans (cp i hi))
    linarith
  · rw [max_eq_left h] at g
    have := mul_le_mul_of_nonneg_left (cp i hi) (hp i hi)
    have := mul_nonneg (hm i hi) (ht.trans (cm i hi))
    linarith

theorem affine_growth (M C : ℝ) (hM : 1≤M) (hC : 0≤C) (u : ℕ → ℝ)
    (start : u 0 ≤ 1) (step : ∀ n, u (n+1) ≤ M*u n+C) (n : ℕ) :
    u n ≤ (1+n*C)*M^n := by
  induction n with
  | zero => simpa
  | succ n ih =>
    have h := mul_le_mul_of_nonneg_left ih (show 0≤M by linarith)
    have hc := mul_le_mul_of_nonneg_left (one_le_pow₀ hM (n:=n+1)) hC
    rw [pow_succ] at hc ⊢
    push_cast
    nlinarith only [step n,h,hc]

/-- At the shared tilt, the two log tail bounds lie on the same line. -/
theorem tangent_mix (θ u v logG logz : ℝ) :
    θ*(logG-u*logz)+(1-θ)*(logG-v*logz) =
      logG-(θ*u+(1-θ)*v)*logz := by ring

#print axioms mixture_tail
#print axioms affine_growth
#print axioms tangent_mix
end CompoundPrefix
