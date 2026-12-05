import QueryAdaptiveTilt
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace QueryDiscount.BlockConcentration
open Finset Filter Adaptive
open scoped BigOperators Topology

/-- The two constants depend only on the two normalized means; in particular
the number of possible block trees and the block alphabet may vary. -/
theorem uniform_tail (t u : ℝ) (hu : 0 ≤ u) (hu1 : u ≤ 1) (gap : t < u) :
    ∃ρ : ℝ,0≤ρ ∧ ρ<1 ∧ ∀ {X A : Type} [Fintype X] (p d : A → X → ℝ)
      (pos : ∀a x,0<p a x) (norm : ∀a,∑x,p a x=1)
      (cost : ∀a x,0≤d a x ∧ d a x≤1) (mean : ∀a,u≤∑x,p a x*d a x)
      (m : ℕ) (T : Plan X A m),
      (∑w,if payoff d T w ≤ t*m then weight p T w else 0) ≤ ρ^m := by
  classical
  let v (b : Bool) := if b then u else 1-u
  let f (b : Bool) : ℝ := if b then -1 else 0
  have vn : ∑b,v b=1 := by simp [v]
  have low : ∑b,v b*f b < -t := by simp [v,f];linarith
  obtain ⟨s,sm,sp⟩ := ((moment_small univ v f vn low).and
    (show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin)).exists
  let B := Real.exp (s*t)
  let C := Real.exp (s*(t-1))
  let ρ := (1-u)*B+u*C
  have cb : C≤B := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) sp.le)
  have rsp : ρ < 1 := by simpa [ρ,B,C,v,f,sub_eq_add_neg,add_comm,add_left_comm,add_assoc] using sm
  have rp : 0≤ρ := add_nonneg (mul_nonneg (sub_nonneg.mpr hu1) (Real.exp_nonneg _)) (mul_nonneg hu (Real.exp_nonneg _))
  refine ⟨ρ,rp,rsp,?_⟩
  intro X A _ p d pos norm cost mean m T
  have bound (a : A) : (∑x,p a x*Real.exp (s*(-d a x-(-t)))) ≤ ρ := by
    have chord (x : X) : Real.exp (s*(-d a x-(-t))) ≤ (1-d a x)*B+d a x*C := by
      have expAt : s*(-d a x-(-t)) = (1-d a x)*(s*t)+(d a x)*(s*(t-1)) := by ring
      rw [expAt]
      exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) (sub_nonneg.mpr (cost a x).2) (cost a x).1 (by ring)
    have h := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (chord x) (pos a x).le)
    have eq (x : X) : p a x*((1-d a x)*B+d a x*C)=p a x*B+(p a x*d a x)*(C-B) := by ring
    simp_rw [eq,sum_add_distrib,←sum_mul,norm,one_mul] at h
    exact h.trans (by dsimp [ρ];nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (mean a)) (sub_nonpos.mpr cb)])
  apply le_trans _ (path_moment p (fun a x => -d a x) (fun a x => (pos a x).le) s (-t) ρ bound T)
  apply sum_le_sum
  intro w _
  rw [negative_path]
  split
  · rename_i h
    apply le_mul_of_one_le_right (mass_pos p pos T w).le
    apply Real.one_le_exp
    exact mul_nonneg sp.le (by linarith)
  · exact mul_nonneg (mass_pos p pos T w).le (Real.exp_nonneg _)

#print axioms uniform_tail
end QueryDiscount.BlockConcentration
