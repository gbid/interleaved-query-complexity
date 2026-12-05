import QueryEntropyRate

namespace QueryDiscount.EntropyReach
open Finset Cert EntropyPhysical EntropyRate
open scoped BigOperators

/-- Finite branching together with rank decrease on each nonidentity transition
gives a finite closed set containing any prescribed root. -/
theorem enclosure {R A : Type} [Fintype A] (d : R→ℕ) (step : R→A→R)
    (desc : ∀r a,step r a=r ∨ d (step r a)<d r) (r : R) :
    ∃S : Finset R,r∈S ∧ ∀x∈S,∀a,step x a∈S := by
  classical
  induction r using (measure d).wf.induction with
  | h r ih =>
    have child (a : A) : ∃L : Finset R,(step r a≠r → step r a∈L) ∧ ∀x∈L,∀i,step x i∈L := by
      by_cases e : step r a=r
      · exact ⟨∅,fun no => False.elim (no e),by simp⟩
      · obtain ⟨L,hL,c⟩ := ih _ ((desc r a).resolve_left e)
        exact ⟨L,fun _ => hL,c⟩
    choose L first close using child
    let S := insert r (univ.biUnion L)
    refine ⟨S,mem_insert_self ..,?_⟩
    intro x hx a
    rcases mem_insert.mp hx with e|inside
    · subst x
      by_cases fixed : step r a=r
      · simp [S,fixed]
      · exact mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,first a fixed⟩)
    · obtain ⟨j,_,hj⟩ := mem_biUnion.mp inside
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,mem_univ _,close j x hj a⟩)

#print axioms enclosure
end QueryDiscount.EntropyReach
