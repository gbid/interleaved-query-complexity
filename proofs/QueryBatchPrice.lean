import QueryGridRecursion

namespace QueryDiscount.BatchPrice
open Finset Cert EnvelopeContact GridRecursion
open scoped BigOperators
variable {X Q Z I : Type} [Fintype I] [DecidableEq I]

/-- Unnormalized leaf mass after one precommitted list of row probes. No answer
can alter the rest of the list. A new policy can be chosen at its leaves. -/
noncomputable def evaluate (M : Model X Q Z) (q : Q) : List I → (Box X I → ℝ) → Box X I → ℝ
  | [],f,S => f S
  | i::rest,f,S => evaluate M q rest f (next M S (i,q) true)+evaluate M q rest f (next M S (i,q) false)

def Contact (M : Model X Q Z) (v : Finset X→ℕ→ℝ) (mesh : ℝ) (r : ℕ) (U : Finset X) (q : Q) : Prop :=
  factor M v r U = Real.exp (mesh*r)*
    (factor M v r (child M U q true)+factor M v r (child M U q false))

theorem simultaneous [Fintype Q] [Fintype Z] (M : Model X Q Z) (v : Finset X → ℕ → ℝ) (mesh : ℝ) (r : ℕ) (q : Q)
    (indices : List I) (distinct : indices.Nodup) (S : Box X I)
    (contact : ∀ i∈indices, Contact M v mesh r (S i) q) (b : ℕ) :
    evaluate M q indices (EnvelopeContact.bound M v mesh b r) S =
      EnvelopeContact.bound M v mesh (b+indices.length) r S := by
  induction indices generalizing S with
  | nil => simp [evaluate]
  | cons i l ih =>
    obtain ⟨absent,nodup⟩ := List.nodup_cons.mp distinct
    have old (y : Bool) (k) (hk : k∈l) : next M S (i,q) y k=S k := by
      have ne : k≠i := by rintro rfl;exact absent hk
      simp [next,Function.update_of_ne ne]
    have cont (y : Bool) (k) (hk : k∈l) : Contact M v mesh r (next M S (i,q) y k) q := by
      rw [old y k hk];exact contact k (by simp [hk])
    simp only [evaluate,List.length_cons,ih nodup _ (cont true),ih nodup _ (cont false)]
    simpa [Nat.add_assoc] using recurse M v mesh (b+l.length) r S i q (contact i (by simp))

noncomputable def inventory [DecidableEq X] (S : Box X I) : ℕ :=
  (univ.image S).sum (fun U => U.card-1)

/-- Removing one entire cohort leaves only its two proper child sets and old
cohorts. Set deduplication can only improve the inventory bound. -/
theorem decrease [DecidableEq X] (S T : Box X I) (U Y N : Finset X)
    (live : U∈univ.image S) (yp : 0<Y.card) (np : 0<N.card) (split : Y.card+N.card=U.card)
    (change : ∀i,T i=Y ∨ T i=N ∨ (T i=S i ∧ S i≠U)) :
    inventory T < inventory S := by
  classical
  let old := (univ.image S).erase U
  let cost (s : Finset X) := s.card-1
  have incl : univ.image T ⊆ insert Y (insert N old) := by
    intro V hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    rcases change i with eq | eq | ⟨eq,ne⟩
    · simp [eq]
    · simp [eq]
    · simp [old,eq,ne,mem_image_of_mem S (mem_univ i)]
  have insert_bound (x : Finset X) (F : Finset (Finset X)) :
      (insert x F).sum cost ≤ F.sum cost + cost x := by
    by_cases mem : x∈F
    · simp [insert_eq_of_mem mem]
    · rw [sum_insert (by simpa using mem),Nat.add_comm]
  have smaller := sum_le_sum_of_subset_of_nonneg (f:=cost) incl (fun _ _ _ => Nat.zero_le _)
  change (univ.image T).sum cost ≤ (insert Y (insert N old)).sum cost at smaller
  have oldSum : old.sum cost+cost U=(univ.image S).sum cost := sum_erase_add _ _ live
  have less : cost Y + cost N < cost U := by dsimp [cost];omega
  change (univ.image T).sum cost < (univ.image S).sum cost
  have first := insert_bound Y (insert N old)
  have second := insert_bound N old
  omega

#print axioms simultaneous
#print axioms decrease
end QueryDiscount.BatchPrice
