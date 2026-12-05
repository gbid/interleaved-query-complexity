import QueryEnvelopeContact

namespace QueryDiscount.GridMinorant
open Set

/-- Curvature and obstacle constraints on the finite grid 0,...,N. -/
def Feasible (N : ℕ) (f v : ℕ → ℝ) : Prop :=
  (∀ j ≤ N, v j ≤ f j) ∧
  ∀ j, 0 < j → j < N → 2 * v j ≤ v (j-1) + v (j+1)

noncomputable def hull (N : ℕ) (f : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j ≤ N then sSup {y | ∃ v, Feasible N f v ∧ v j = y} else 0

theorem maximal {N : ℕ} {f v : ℕ → ℝ} (hv : Feasible N f v) {j : ℕ} (hj : j ≤ N) :
    v j ≤ hull N f j := by
  unfold hull
  rw [ite_eq_left hj]
  apply le_csSup (a := v j) (s := {y | ∃ v, Feasible N f v ∧ v j = y})
  · exact ⟨f j, fun y ⟨w, hw, eq⟩ => eq ▸ hw.1 j hj⟩
  · exact ⟨v,hv,rfl⟩

theorem zero_feasible {N : ℕ} {f : ℕ → ℝ} (hf : ∀j≤N, 0≤f j) :
    Feasible N f (fun _ => 0) := ⟨hf,by simp⟩

theorem feasible {N : ℕ} {f : ℕ → ℝ} (hf : ∀j≤N, 0≤f j) :
    Feasible N f (hull N f) := by
  have ne (j : ℕ) : Set.Nonempty {y | ∃v, Feasible N f v ∧ v j = y} :=
    ⟨0,fun _ => 0,zero_feasible hf,rfl⟩
  constructor
  · intro j hj
    unfold hull
    rw [ite_eq_left hj]
    exact csSup_le (ne j) (fun y ⟨v,hv,eq⟩ => eq ▸ hv.1 j hj)
  · intro j left right
    have le : hull N f j ≤ (hull N f (j-1) + hull N f (j+1)) / 2 := by
      conv_lhs => unfold hull
      rw [ite_eq_left right.le]
      apply csSup_le (ne j)
      intro y ⟨v,hv,eq⟩
      have a := hv.2 j left right
      have b := maximal hv (j := j-1) (by omega)
      have c := maximal hv (j := j+1) (by omega)
      linarith
    linarith

theorem nonneg {N : ℕ} {f : ℕ → ℝ} (hf : ∀j≤N, 0≤f j) (j : ℕ) :
    0 ≤ hull N f j := by
  by_cases hj : j ≤ N
  · exact maximal (zero_feasible hf) hj
  · simp [hull,hj]

/-- Raising one grid entry to its obstacle or its neighboring chord gives another
minorant. Maximality implies the contact/affinity alternative. -/
theorem contact {N : ℕ} {f : ℕ → ℝ} (hf : ∀j≤N, 0≤f j) (j : ℕ) (hj : j ≤ N) :
    hull N f j = f j ∨
    (0 < j ∧ j < N ∧ 2 * hull N f j = hull N f (j-1) + hull N f (j+1)) := by
  let v := hull N f
  have hv : Feasible N f v := feasible hf
  let w := if 0 < j ∧ j < N then min (f j) ((v (j-1)+v (j+1))/2) else f j
  have fw : w ≤ f j := by unfold w; split <;> simp
  have vw : v j ≤ w := by
    unfold w
    split
    · rename_i h
      exact le_min (hv.1 j hj) (by linarith [hv.2 j h.1 h.2])
    · exact hv.1 j hj
  let u := Function.update v j w
  have vu (k : ℕ) : v k ≤ u k := by
    by_cases eq : k = j
    · subst k; simpa [u] using vw
    · simp [u,Function.update_of_ne eq]
  have hu : Feasible N f u := by
    constructor
    · intro k hk
      by_cases eq : k = j
      · subst k; simpa [u] using fw
      · simpa [u,Function.update_of_ne eq] using hv.1 k hk
    · intro k lo hi
      by_cases eq : k = j
      · subst k
        have h : w ≤ (v (j-1)+v (j+1))/2 := by
          simp [w,lo,hi]
        have e : u j = w := by simp [u]
        rw [e]
        linarith [vu (j-1),vu (j+1)]
      · have e : u k = v k := Function.update_of_ne eq _ _
        rw [e]
        linarith [hv.2 k lo hi,vu (k-1),vu (k+1)]
  have upper : w ≤ v j := by simpa [u,v] using maximal hu hj
  have eq := le_antisymm vw upper
  by_cases inter : 0 < j ∧ j < N
  · have eq' : v j = min (f j) ((v (j-1)+v (j+1))/2) := by simpa [w,inter] using eq
    rcases le_total (f j) ((v (j-1)+v (j+1))/2) with small | large
    · exact Or.inl (eq'.trans (min_eq_left small))
    · have k := eq'.trans (min_eq_right large)
      exact Or.inr ⟨inter.1,inter.2,by change 2*v j=v (j-1)+v (j+1);linarith⟩
  · exact Or.inl (by simpa [w,inter,v] using eq)

#print axioms feasible
#print axioms contact
end QueryDiscount.GridMinorant
