import QueryDiscount
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type}

def accepted (M : Model X Q Z) (T : Tree Q Z) (x : X) : ℝ :=
  if M.valid x (T.output M.test x) then M.mass x else 0

def expected (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) := ∑ x ∈ U, M.mass x * T.depth M.test x

def exactOn (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) : Prop :=
  ∀ x ∈ U, 0 < M.mass x → M.valid x (T.output M.test x) = true

noncomputable def tilted (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) (t s : ℝ) :=
  ∑ x ∈ U, accepted M T x * Real.exp (s*(t - T.depth M.test x))

theorem tilted_score (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) (t s : ℝ) :
    tilted M U T t s = Real.exp (s*t) * score M (Real.exp (-s)) U T := by
  unfold tilted score
  rw [mul_sum]
  apply sum_congr rfl
  intro x _
  rw [show s*(t-T.depth M.test x) = s*t + (T.depth M.test x:ℝ)*(-s) by ring,
    Real.exp_add,Real.exp_nat_mul]
  unfold accepted
  split <;> ring

theorem tilted_deriv (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) (t : ℝ) :
    HasDerivAt (tilted M U T t)
      (∑ x ∈ U, accepted M T x * (t - T.depth M.test x)) 0 := by
  apply HasDerivAt.fun_sum
  intro x _
  let d : ℝ := t - T.depth M.test x
  have H := (((hasDerivAt_id (0:ℝ)).mul_const d).exp).const_mul (accepted M T x)
  simpa [d] using H

theorem endpoint_tree (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    (T : Tree Q Z) (t : ℝ) (low : exactOn M U T → t < expected M U T) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), tilted M U T t s < 1 := by
  classical
  have atZero : tilted M U T t 0 = ∑ x ∈ U,accepted M T x := by simp [tilted]
  have dom (x : X) : accepted M T x ≤ M.mass x := by
    unfold accepted; split <;> simp [M.nonneg]
  have atMost : ∑ x ∈ U,accepted M T x ≤ 1 := norm ▸ sum_le_sum (fun x _ => dom x)
  have der := tilted_deriv M U T t
  rcases atMost.lt_or_eq with small | full
  · exact (der.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const
      (atZero.trans_lt small)
  have eq : ∀ x ∈ U, accepted M T x = M.mass x :=
    (sum_eq_sum_iff_of_le (fun x _ => dom x)).mp (full.trans norm.symm)
  have correct : exactOn M U T := by
    intro x hx pos
    by_contra fail
    have e := eq x hx
    simp [accepted,fail] at e
    linarith
  have neg : ∑ x ∈ U, accepted M T x * (t - T.depth M.test x) < 0 := by
    have split : (∑ x ∈ U, accepted M T x * (t - T.depth M.test x)) =
        (∑ x ∈ U,M.mass x)*t - expected M U T := by
      unfold expected;rw [sum_mul,←sum_sub_distrib];apply sum_congr rfl
      intro x hx;rw [eq x hx];ring
    rw [split,norm,one_mul];linarith [low correct]
  have slopes := der.tendsto_slope_zero_right.eventually_lt_const neg
  have pos : ∀ᶠ s in 𝓝[>] (0:ℝ),0<s := self_mem_nhdsWithin
  filter_upwards [slopes,pos] with s hs hp
  simp only [zero_add,smul_eq_mul,atZero,full] at hs
  have := (mul_neg_iff.mp hs).resolve_right (by intro h; linarith [inv_pos.mpr hp,h.1])
  linarith [this.2]

variable [Fintype Q] [Fintype Z] [Nonempty Z]
theorem endpoint (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    (t : ℝ) (low : ∀ T : Tree Q Z, exactOn M U T → t < expected M U T) :
    ∃ s : ℝ, 0 < s ∧ Real.exp (s*t) * value M (Real.exp (-s)) U < 1 := by
  classical
  have all : ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ T ∈ catalogue Q Z U.card,tilted M U T t s < 1 :=
    (eventually_all_finset _).mpr (fun T _ => endpoint_tree M U norm T t (low T))
  obtain ⟨s,hs,pos⟩ := (all.and (show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin)).exists
  obtain ⟨T,mem,eq⟩ := value_eq M (Real.exp (-s)) U
  exact ⟨s,pos,by rw [eq,←tilted_score]; exact hs T mem⟩

#print axioms endpoint
end QueryDiscount
