import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Quasiconvex
import Mathlib.Tactic

namespace QueryDiscount
open Finset
open scoped BigOperators
variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

def payoff (c : I → J → ℝ) (u : I → ℝ) (v : J → ℝ) := ∑ i, u i * ∑ j,v j*c i j

theorem finite_game (c : I → J → ℝ) :
    ∃ u ∈ stdSimplex ℝ I, ∃ v ∈ stdSimplex ℝ J, ∃ L : ℝ,
      (∀ j,∑ i,u i*c i j ≤ L) ∧ (∀ i,L ≤ ∑ j,v j*c i j) := by
  classical
  have nc (K : Type) [Fintype K] [Nonempty K] : (stdSimplex ℝ K).Nonempty :=
    ⟨_,single_mem_stdSimplex ℝ (Classical.choice ‹Nonempty K›)⟩
  have cx (v : J → ℝ) : Continuous (fun u => payoff c u v) := by unfold payoff;fun_prop
  have cy (u : I → ℝ) : Continuous (fun v => payoff c u v) := by unfold payoff;fun_prop
  have vx (v : J → ℝ) : ConvexOn ℝ (stdSimplex ℝ I) (fun u => payoff c u v) := by
    refine ⟨convex_stdSimplex _ _,?_⟩
    intro x _ y _ a b _ _ _
    apply le_of_eq
    simp only [payoff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring
  have vy (u : I → ℝ) : ConcaveOn ℝ (stdSimplex ℝ J) (fun v => payoff c u v) := by
    refine ⟨convex_stdSimplex _ _,?_⟩
    intro x _ y _ a b _ _ _
    apply le_of_eq
    simp only [payoff,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,sum_add_distrib,mul_add,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intro i _ <;> apply sum_congr rfl <;> intro j _ <;> ring
  obtain ⟨u,hu,v,hv,h⟩ := Sion.exists_isSaddlePointOn (nc I) (convex_stdSimplex ℝ I)
    (isCompact_stdSimplex ℝ I) (fun v _ => (cx v).continuousOn.lowerSemicontinuousOn)
    (fun v _ => (vx v).quasiconvexOn) (convex_stdSimplex ℝ J) (nc J) (isCompact_stdSimplex ℝ J)
    (fun u _ => (cy u).continuousOn.upperSemicontinuousOn) (fun u _ => (vy u).quasiconcaveOn)
  refine ⟨u,hu,v,hv,payoff c u v,?_,?_⟩
  · intro j
    have le := h u hu _ (single_mem_stdSimplex ℝ j)
    simpa [payoff,Pi.single_apply] using le
  · intro i
    have le := h _ (single_mem_stdSimplex ℝ i) v hv
    simpa [payoff,Pi.single_apply] using le

#print axioms finite_game
end QueryDiscount
