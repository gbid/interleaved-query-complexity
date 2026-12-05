import QueryMeanLimit
namespace QueryDiscount
open Finset
variable {X Q Z : Type} [Fintype Q] [Fintype Z] [Nonempty Z]

theorem reduce_tree (M : Model X Q Z) (T : Tree Q Z) (U : Finset X) :
    ∃ B ∈ catalogue Q Z U.card, ∀ x ∈ U,
      B.output M.test x = T.output M.test x ∧ B.depth M.test x ≤ T.depth M.test x := by
  classical
  induction T generalizing U with
  | leaf z => exact ⟨_,leaf_mem z _,fun _ _ => ⟨rfl,le_rfl⟩⟩
  | ask q a b ia ib =>
    by_cases ey : yes M U q = ∅
    · obtain ⟨C,hc,h⟩ := ib U
      refine ⟨C,hc,?_⟩
      intro x hx
      have n : ¬ M.test q x = true := fun y => by
        have mem : x ∈ yes M U q := mem_filter.mpr ⟨hx,y⟩
        simp [ey] at mem
      simpa only [Tree.output,Tree.depth,n,Bool.false_eq_true,ite_false] using
        And.intro (h x hx).1 ((h x hx).2.trans (Nat.le_succ _))
    by_cases en : no M U q = ∅
    · obtain ⟨C,hc,h⟩ := ia U
      refine ⟨C,hc,?_⟩
      intro x hx
      have y : M.test q x = true := by
        by_contra n
        have mem : x ∈ no M U q := mem_filter.mpr ⟨hx,n⟩
        simp [en] at mem
      simpa only [Tree.output,Tree.depth,y,ite_true] using
        And.intro (h x hx).1 ((h x hx).2.trans (Nat.le_succ _))
    obtain ⟨A,ha,outa⟩ := ia (yes M U q)
    obtain ⟨B,hb,outb⟩ := ib (no M U q)
    have card := card_filter_add_card_filter_not (s:=U) (p:=fun x => M.test q x = true)
    change (yes M U q).card + (no M U q).card = U.card at card
    have ap := card_pos.mpr (nonempty_iff_ne_empty.mpr ey)
    have bp := card_pos.mpr (nonempty_iff_ne_empty.mpr en)
    have ma := cat_mono (Q:=Q) (Z:=Z) (show (yes M U q).card ≤ U.card-1 by omega) ha
    have mb := cat_mono (Q:=Q) (Z:=Z) (show (no M U q).card ≤ U.card-1 by omega) hb
    refine ⟨.ask q A B,?_,?_⟩
    · convert ask_mem q ma mb using 2;omega
    · intro x hx
      by_cases y : M.test q x = true
      · have result := outa x (mem_filter.mpr ⟨hx,y⟩)
        simpa [Tree.output,Tree.depth,y] using result
      · have result := outb x (mem_filter.mpr ⟨hx,y⟩)
        simpa [Tree.output,Tree.depth,y] using result

open Classical in
noncomputable def exactCatalogue (M : Model X Q Z) (U : Finset X) :=
  (catalogue Q Z U.card).filter (exactOn M U)

theorem reduce_exact (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) (ex : exactOn M U T) :
    ∃ B ∈ exactCatalogue M U,∀ x ∈ U,B.depth M.test x ≤ T.depth M.test x := by
  classical
  obtain ⟨B,mem,h⟩ := reduce_tree M T U
  refine ⟨B,mem_filter.mpr ⟨mem,?_⟩,fun x hx => (h x hx).2⟩
  intro x hx pos;rw [(h x hx).1];exact ex x hx pos

theorem attained_exact (M : Model X Q Z) (U : Finset X) (existsT : ∃ T,exactOn M U T) :
    ∃ A : Tree Q Z, exactOn M U A ∧ ∀ T : Tree Q Z,exactOn M U T → expected M U A ≤ expected M U T := by
  classical
  obtain ⟨T,ht⟩ := existsT
  obtain ⟨B,hb,_⟩ := reduce_exact M U T ht
  obtain ⟨A,ha,eq⟩ := (exactCatalogue M U).exists_mem_eq_inf' ⟨B,hb⟩ (expected M U)
  refine ⟨A,(mem_filter.mp ha).2,?_⟩
  intro C hc
  obtain ⟨E,he,h⟩ := reduce_exact M U C hc
  rw [←eq];apply le_trans (inf'_le _ he)
  exact sum_le_sum (fun x hx => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h x hx)) (M.nonneg x))

#print axioms attained_exact
end QueryDiscount
