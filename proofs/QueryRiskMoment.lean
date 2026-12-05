import QueryPrune

namespace QueryDiscount.RiskMoment
open Finset
open scoped BigOperators
variable {X Q Z : Type}
def Exact (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) : Prop :=
  ∀ x ∈ U, M.valid x (T.output M.test x) = true

variable [Fintype Q] [Fintype Z] [Nonempty Z]

theorem minimizer (M : Model X Q Z) {z : ℝ} (hz : 1 ≤ z) (U : Finset X)
    (existsT : ∃ T, Exact M U T) :
    ∃ A, Exact M U A ∧ ∀ T, Exact M U T → score M z U A ≤ score M z U T := by
  classical
  let L := (catalogue Q Z U.card).filter (Exact M U)
  have prune (T : Tree Q Z) (ht : Exact M U T) : ∃ B ∈ L, score M z U B ≤ score M z U T := by
    obtain ⟨B,hb,h⟩ := reduce_tree M T U
    have ex : Exact M U B := by intro x hx; rw [(h x hx).1]; exact ht x hx
    refine ⟨B,mem_filter.mpr ⟨hb,ex⟩,sum_le_sum (fun x hx => ?_)⟩
    simp only [ex x hx,ht x hx,ite_true]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hz (h x hx).2) (M.nonneg x)
  obtain ⟨T, ht⟩ := existsT
  obtain ⟨B, hb, _⟩ := prune T ht
  obtain ⟨A, ha, eq⟩ := L.exists_mem_eq_inf' ⟨B,hb⟩ (score M z U)
  refine ⟨A,(mem_filter.mp ha).2,?_⟩
  intro T ht
  obtain ⟨C,hc,h⟩ := prune T ht
  exact eq ▸ (inf'_le _ hc).trans h

variable {I : Type} [Fintype I] [DecidableEq I]

theorem tensor (M : Model X Q Z) {z : ℝ} (hz : 1 ≤ z)
    (A : Finset X → Tree Q Z) (ha : ∀ U, Exact M U (A U))
    (opt : ∀ U T, Exact M U T → score M z U (A U) ≤ score M z U T)
    (S : I → Finset X) (T : Tree (I × Q) (I → Z)) (ht : Exact (copies M I) (Fintype.piFinset S) T) :
    (∏ i,score M z (S i) (A (S i))) ≤ score (copies M I) z (Fintype.piFinset S) T := by
  classical
  let F (U : Finset X) := score M z U (A U)
  have zp := zero_le_one.trans hz
  have pos (U : Finset X) : 0 ≤ F U := by
    apply sum_nonneg; intro x hx
    simp only [ha U x hx,ite_true]
    exact mul_nonneg (M.nonneg x) (pow_nonneg zp _)
  change (∏ i,F (S i)) ≤ _
  induction T generalizing S with
  | leaf a =>
    rw [leaf_factor]
    by_cases ne : ∀ i,(S i).Nonempty
    · apply prod_le_prod₀ (fun i _ => pos _) (fun i _ => opt _ (.leaf (a i)) ?_)
      intro x hx
      let w (k : I) := (ne k).choose
      let v := Function.update w i x
      have mem : v ∈ Fintype.piFinset S := by
        apply Fintype.mem_piFinset.mpr;intro k
        by_cases e : k=i
        · subst k; simpa [v] using hx
        · simpa [v,Function.update_of_ne e,w] using (ne k).choose_spec
      have h := ht v mem
      change decide (∀k, M.valid (v k) (a k)=true) = true at h
      simpa [v,Tree.output] using (of_decide_eq_true h) i
    · obtain ⟨i,hi⟩ := not_forall.mp ne
      have e : S i = ∅ := not_nonempty_iff_eq_empty.mp hi
      have vz : F (S i)=0 := by simp [e,F,score]
      rw [prod_eq_zero (mem_univ i) vz]
      exact prod_nonneg (fun k _ => sum_nonneg (fun x _ => by
        simp only [Tree.output,Tree.depth,pow_zero,mul_one];split <;> simp [M.nonneg]))
  | ask iq a b ia ib =>
    rcases iq with ⟨i,q⟩
    let P := copies M I
    let Y := Function.update S i (yes M (S i) q)
    let N := Function.update S i (no M (S i) q)
    have ey : yes P (Fintype.piFinset S) (i,q) = Fintype.piFinset Y :=
      box_filter S i (fun x => M.test q x=true)
    have en : no P (Fintype.piFinset S) (i,q) = Fintype.piFinset N :=
      box_filter S i (fun x => ¬M.test q x=true)
    have ay : Exact P (Fintype.piFinset Y) a := by
      intro x hx; rw [←ey] at hx
      obtain ⟨mem,hit⟩ := mem_filter.mp hx
      simpa [Tree.output,hit,P] using ht x mem
    have bn : Exact P (Fintype.piFinset N) b := by
      intro x hx; rw [←en] at hx
      obtain ⟨mem,miss⟩ := mem_filter.mp hx
      simpa [Tree.output,miss,P] using ht x mem
    have ex : Exact M (S i) (.ask q (A (yes M (S i) q)) (A (no M (S i) q))) := by
      intro x hx
      by_cases hit : M.test q x=true
      · simpa [Tree.output,hit,yes,no] using ha _ x (mem_filter.mpr ⟨hx,hit⟩ : x∈yes M (S i) q)
      · simpa [Tree.output,hit,yes,no] using ha _ x (mem_filter.mpr ⟨hx,hit⟩ : x∈no M (S i) q)
    have localBound := opt _ _ ex
    rw [score_ask] at localBound
    rw [score_ask,ey,en]
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_le_add (ia Y ay) (ib N bn)) zp)
    unfold Y N
    rw [prod_changed,prod_changed,←prod_erase_mul univ (fun j => F (S j)) (mem_univ i),←mul_add,mul_left_comm]
    exact mul_le_mul_of_nonneg_left localBound (prod_nonneg fun _ _ => pos _)

theorem exact_moment_product [Fintype X] (M : Model X Q Z) {z : ℝ} (hz : 1 ≤ z)
    (solvable : ∃ T, Exact M univ T) (n : ℕ) :
    ∃ A : Tree Q Z, Exact M univ A ∧
      (∀ T, Exact M univ T → score M z univ A ≤ score M z univ T) ∧
      Exact (copies M (Fin n)) univ (separate n (fun _ => A)) ∧
      score (copies M (Fin n)) z univ (separate n (fun _ => A)) = score M z univ A ^ n ∧
      ∀ T, Exact (copies M (Fin n)) univ T →
        score M z univ A ^ n ≤ score (copies M (Fin n)) z univ T := by
  classical
  obtain ⟨B,hB⟩ := solvable
  have localopt (U : Finset X) := minimizer M hz U ⟨B,fun x _ => hB x (mem_univ _)⟩
  choose A ha opt using localopt
  refine ⟨A univ,ha _,opt _,?_,?_,?_⟩
  · intro x _
    rw [separate_output]
    simpa [copies] using (show ∀i, M.valid (x i) ((A univ).output M.test (x i))=true from fun i => ha univ (x i) (mem_univ _))
  · simpa using separate_score M z n (fun _ => A univ) (fun _ => univ)
  · intro T ht
    simpa using tensor M hz A ha opt (fun _ : Fin n => univ) T (by simpa using ht)

#print axioms exact_moment_product
end QueryDiscount.RiskMoment
