import QueryBlockConcentration
import QueryBlockEntropy
namespace QueryDiscount.BlockGame
open Finset Adaptive
open scoped BigOperators

/-- Uniform in the action and outcome alphabets. At a block of k physical rows
the entropy budget K can be proportional to k, while the error in probability
on the left depends only on the number of blocks and their normalized means. -/
theorem finite {t u : ℝ} (up : 0≤u) (us : u≤1) (gap : t<u) :
    ∃ρ : ℝ,0≤ρ ∧ ρ<1 ∧ ∀ {X A : Type} [Fintype X] (p q d : A→X→ℝ)
      (_pp : ∀a x,0<p a x) (_qp : ∀a x,0<q a x) (_pn : ∀a,∑x,p a x=1) (_qn : ∀a,∑x,q a x=1)
      (_cost : ∀a x,0≤d a x ∧ d a x≤1) (_mean : ∀a,u≤∑x,q a x*d a x)
      (K : ℝ) (_ent : ∀a,(∑x,q a x*Real.log (q a x/p a x))≤K)
      (m : ℕ) (_mp : 0<m) (T : Plan X A m),
      let E := univ.filter (fun w => t*m<payoff d T w)
      0 < (∑w∈E,weight p T w) ∧ (1-ρ^m)*(-Real.log (∑w∈E,weight p T w)) ≤ K*m+Real.log 2 := by
  classical
  obtain ⟨ρ,rp,rs,tail⟩ := BlockConcentration.uniform_tail t u up us gap
  refine ⟨ρ,rp,rs,?_⟩
  intro X A _ p q d pp qp pn qn cost mean K ent m mp T E
  have sm := tail q d qp qn cost mean m T
  have id : (∑w,if payoff d T w≤t*m then weight q T w else 0)+(∑w∈E,weight q T w)=1 := by
    rw [show (∑w∈E,weight q T w)=(∑w,if t*m<payoff d T w then weight q T w else 0) by simp [E,sum_filter]]
    rw [←sum_add_distrib,←mass_total q qn T]
    apply sum_congr rfl;intro w _
    by_cases h : payoff d T w≤t*m
    · simp [h,not_lt.mpr h]
    · simp [h,lt_of_not_ge h]
  have mass : 1-ρ^m≤∑w∈E,weight q T w := by linarith
  have small : ρ^m<1 := pow_lt_one₀ rp rs mp.ne'
  have ne : E.Nonempty := by
    by_contra miss
    rw [not_nonempty_iff_eq_empty.mp miss,sum_empty] at mass
    linarith
  have ppos : 0<∑w∈E,weight p T w := sum_pos (fun w _ => mass_pos p pp T w) ne
  have cap : (∑w∈E,weight p T w)≤1 := (sum_le_sum_of_subset_of_nonneg (subset_univ _)
    (fun w _ _ => (mass_pos p pp T w).le)).trans_eq (mass_total p pn T)
  have logpos : 0 ≤ -Real.log (∑w∈E,weight p T w) := neg_nonneg.mpr (Real.log_nonpos ppos.le cap)
  exact ⟨ppos,(mul_le_mul_of_nonneg_right mass logpos).trans (BlockEntropy.path_event p q pp qp pn qn K ent T E ne)⟩

#print axioms finite
end QueryDiscount.BlockGame
