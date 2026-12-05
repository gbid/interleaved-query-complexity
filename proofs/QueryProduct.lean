import QueryDiscount
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace QueryDiscount
open Finset
open scoped BigOperators
variable {X Q Z I : Type} [Fintype I] [DecidableEq I]

noncomputable def copies (M : Model X Q Z) (I : Type) [Fintype I] :
    Model (I → X) (I × Q) (I → Z) := by
  classical
  exact {
    mass := fun x => ∏ i, M.mass (x i)
    nonneg := fun _ => prod_nonneg (fun _ _ => M.nonneg _)
    test := fun jq x => M.test jq.2 (x jq.1)
    valid := fun x z => decide (∀ i, M.valid (x i) (z i) = true) }

theorem box_filter (S : I → Finset X) (j : I) (P : X → Prop) [DecidablePred P] :
    (Fintype.piFinset S).filter (fun x => P (x j)) =
      Fintype.piFinset (Function.update S j ((S j).filter P)) := by
  classical
  rw [Fintype.piFinset_update_eq_filter_piFinset_mem _ _ (filter_subset _ _)]
  ext x
  simp only [mem_filter,Fintype.mem_piFinset]
  constructor
  · exact fun ⟨all,h⟩ => ⟨all, all j,h⟩
  · exact fun ⟨all,_,h⟩ => ⟨all,h⟩

theorem leaf_factor (M : Model X Q Z) (h : ℝ) (S : I → Finset X) (z : I → Z) :
    score (copies M I) h (Fintype.piFinset S) (.leaf z) =
    ∏ i, score M h (S i) (.leaf (z i)) := by
  classical
  simp only [score, Tree.output,Tree.depth,pow_zero,mul_one,copies,decide_eq_true_eq]
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro x _
  by_cases all : ∀ i, M.valid (x i) (z i) = true
  · simp [all]
  · obtain ⟨i,hi⟩ := not_forall.mp all
    rw [if_neg all]
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem prod_changed (S : I → Finset X) (F : Finset X → ℝ) (j : I) (U : Finset X) :
    (∏ i, F (Function.update S j U i)) = (∏ i ∈ univ.erase j,F (S i))*F U := by
  classical
  rw [← prod_erase_mul univ (fun i => F (Function.update S j U i)) (mem_univ j)]
  simp only [Function.update_self]
  congr 1; apply prod_congr rfl
  intro i hi
  rw [Function.update_of_ne (mem_erase.mp hi).1]

variable [Fintype Q] [Fintype Z] [Nonempty Z]

theorem tensor_bound (M : Model X Q Z) {h : ℝ} (pos : 0 ≤ h) (le : h ≤ 1)
    (T : Tree (I × Q) (I → Z)) (S : I → Finset X) :
    score (copies M I) h (Fintype.piFinset S) T ≤ ∏ i, value M h (S i) := by
  classical
  induction T generalizing S with
  | leaf z =>
    rw [leaf_factor]
    apply prod_le_prod₀
    · intro i _; apply sum_nonneg; intro x _; simp only [Tree.depth,pow_zero,mul_one];split <;> simp [M.nonneg]
    · intro i _; exact score_le _ _ _ (leaf_mem _ _)
  | ask jq a b ia ib =>
    rcases jq with ⟨j,q⟩
    rw [score_ask]
    have ey : yes (copies M I) (Fintype.piFinset S) (j,q) =
        Fintype.piFinset (Function.update S j (yes M (S j) q)) :=
      box_filter S j (fun x => M.test q x = true)
    have en : no (copies M I) (Fintype.piFinset S) (j,q) =
        Fintype.piFinset (Function.update S j (no M (S j) q)) :=
      box_filter S j (fun x => ¬M.test q x = true)
    rw [ey,en]
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add (ia _) (ib _)) pos)
    rw [prod_changed,prod_changed,←prod_erase_mul univ (fun i => value M h (S i)) (mem_univ j)]
    let c := ∏ i ∈ univ.erase j, value M h (S i)
    change h * (c*_+c*_) ≤ c*_
    rw [←mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (value_split M pos le (S j) q)
      (prod_nonneg fun _ _ => value_nonneg _ _ _)

#print axioms tensor_bound
end QueryDiscount
