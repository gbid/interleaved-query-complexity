import Mathlib
namespace BooleanPromiseBarrier

def pos (a : Fin 4) (q : Fin 7) : Bool :=
  decide (q.val = a.val ∨ q.val = 4+(if a.val<2 then 0 else a.val-1))
def neg (a : Fin 4) (q : Fin 7) : Bool := decide (q.val = a.val)

theorem no_short_zero (S : Finset (Fin 7)) (h : S.card ≤ 2) :
    ∃ a : Fin 4, ∀ q ∈ S, pos a q = false := by
  revert S
  decide +kernel

theorem no_short_one (S : Finset (Fin 7)) (h : S.card ≤ 3) :
    ∃ a : Fin 4, ∀ q ∈ S, neg a q = false := by
  revert S
  decide +kernel

theorem too_many_zero_rows (n rowcount budget : ℕ) (h : budget < 3*rowcount)
    (queries : Fin n → ℕ) (Z : Finset (Fin n)) (hZ : Z.card=rowcount)
    (hc : ∀ i∈Z, 3≤queries i) : budget < ∑ i, queries i := by
  have hh : ∑ _ ∈ Z, 3 ≤ ∑ i ∈ Z, queries i := Finset.sum_le_sum hc
  have hsum : ∑ i ∈ Z, queries i ≤ ∑ i, queries i :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Z) (by intros; omega)
  simp [hZ] at hh
  omega

#print axioms no_short_zero
#print axioms no_short_one
#print axioms too_many_zero_rows
end BooleanPromiseBarrier
