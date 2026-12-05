import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace QueryDiscount
open Finset
open scoped BigOperators
inductive Tree (Q Z : Type) where
  | leaf (z : Z)
  | ask (q : Q) (yes no : Tree Q Z)
  deriving DecidableEq

variable {X Q Z : Type}
def Tree.output (test : Q → X → Bool) : Tree Q Z → X → Z
  | .leaf z, _ => z
  | .ask q a b, x => if test q x then a.output test x else b.output test x

def Tree.depth (test : Q → X → Bool) : Tree Q Z → X → ℕ
  | .leaf _, _ => 0
  | .ask q a b, x => (if test q x then a.depth test x else b.depth test x) + 1

structure Model (X Q Z : Type) where
  mass : X → ℝ
  nonneg : ∀ x, 0 ≤ mass x
  test : Q → X → Bool
  valid : X → Z → Bool

def score (M : Model X Q Z) (h : ℝ) (U : Finset X) (T : Tree Q Z) : ℝ :=
  ∑ x ∈ U, if M.valid x (T.output M.test x) then M.mass x * h ^ T.depth M.test x else 0

def yes (M : Model X Q Z) (U : Finset X) (q : Q) := U.filter (fun x => M.test q x = true)
def no (M : Model X Q Z) (U : Finset X) (q : Q) := U.filter (fun x => ¬M.test q x = true)

theorem score_ask (M : Model X Q Z) (h : ℝ) (U : Finset X) (q : Q) (a b : Tree Q Z) :
    score M h U (.ask q a b) = h * (score M h (yes M U q) a + score M h (no M U q) b) := by
  classical
  unfold score yes no
  rw [← sum_filter_add_sum_filter_not U (fun x => M.test q x = true), mul_add, mul_sum, mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro x hx
  · have eq := (mem_filter.mp hx).2
    simp only [Tree.output,Tree.depth,eq,ite_true,pow_succ]
    split <;> ring
  · have eq := (mem_filter.mp hx).2
    simp only [Tree.output,Tree.depth,eq,Bool.false_eq_true,ite_false,pow_succ]
    split <;> ring

variable [Fintype Q] [Fintype Z] [Nonempty Z]
noncomputable def catalogue (Q Z : Type) [Fintype Q] [Fintype Z] : ℕ → Finset (Tree Q Z) := by
  classical
  exact fun n => Nat.rec (univ.image Tree.leaf) (fun _ s =>
    s ∪ (univ ×ˢ (s ×ˢ s)).image (fun p => Tree.ask p.1 p.2.1 p.2.2)) n

theorem cat_step (k : ℕ) : catalogue Q Z k ⊆ catalogue Q Z (k+1) := by
  classical
  exact subset_union_left

theorem cat_mono {a b : ℕ} (le : a ≤ b) : catalogue Q Z a ⊆ catalogue Q Z b :=
  (monotone_nat_of_le_succ (fun i => cat_step (Q:=Q) (Z:=Z) i)) le

theorem leaf_mem (z : Z) (k : ℕ) : Tree.leaf z ∈ catalogue Q Z k := by
  classical
  apply cat_mono (Nat.zero_le k)
  simp [catalogue]

theorem cat_nonempty (k : ℕ) : (catalogue Q Z k).Nonempty :=
  ⟨_,leaf_mem (Classical.choice ‹Nonempty Z›) k⟩

theorem ask_mem (q : Q) {k : ℕ} {a b : Tree Q Z} (ha : a ∈ catalogue Q Z k)
    (hb : b ∈ catalogue Q Z k) : Tree.ask q a b ∈ catalogue Q Z (k+1) := by
  classical
  apply mem_union_right
  exact mem_image.mpr ⟨(q,a,b), mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨ha,hb⟩⟩,rfl⟩

noncomputable def value (M : Model X Q Z) (h : ℝ) (U : Finset X) : ℝ :=
  (catalogue Q Z U.card).sup' (cat_nonempty _) (score M h U)

theorem score_le (M : Model X Q Z) (h : ℝ) (U : Finset X)
    {T : Tree Q Z} (mem : T ∈ catalogue Q Z U.card) : score M h U T ≤ value M h U :=
  le_sup' _ mem

theorem value_eq (M : Model X Q Z) (h : ℝ) (U : Finset X) :
    ∃ T ∈ catalogue Q Z U.card, value M h U = score M h U T :=
  exists_mem_eq_sup' (cat_nonempty _) _

theorem value_nonneg (M : Model X Q Z) (h : ℝ) (U : Finset X) : 0 ≤ value M h U := by
  let z := Classical.choice ‹Nonempty Z›
  apply le_trans _ (score_le M h U (leaf_mem z _))
  apply sum_nonneg
  intro x _
  simp only [Tree.depth,pow_zero,mul_one]
  split <;> simp [M.nonneg]

theorem value_empty (M : Model X Q Z) (h : ℝ) : value M h ∅ = 0 := by
  obtain ⟨a,_,eq⟩ := value_eq M h ∅
  simp [eq,score]

theorem value_split (M : Model X Q Z) {h : ℝ} (pos : 0 ≤ h) (le : h ≤ 1) (U : Finset X) (q : Q) :
    h * (value M h (yes M U q) + value M h (no M U q)) ≤ value M h U := by
  classical
  have partition : yes M U q ∪ no M U q = U := by
    exact filter_union_filter_not_eq _ _
  by_cases aempty : yes M U q = ∅
  · simp [aempty] at partition
    rw [aempty, value_empty,zero_add,partition]
    exact mul_le_of_le_one_left (value_nonneg M h U) le
  by_cases bempty : no M U q = ∅
  · simp [bempty] at partition
    rw [bempty, value_empty,add_zero,partition]
    exact mul_le_of_le_one_left (value_nonneg M h U) le
  obtain ⟨a,ha,ea⟩ := value_eq M h (yes M U q)
  obtain ⟨b,hb,eb⟩ := value_eq M h (no M U q)
  rw [ea,eb,←score_ask]
  apply score_le
  have card := card_filter_add_card_filter_not (s:=U) (p:=fun x => M.test q x = true)
  change (yes M U q).card + (no M U q).card = U.card at card
  have ap := card_pos.mpr (nonempty_iff_ne_empty.mpr aempty)
  have bp := card_pos.mpr (nonempty_iff_ne_empty.mpr bempty)
  have am := cat_mono (Q:=Q) (Z:=Z) (show (yes M U q).card ≤ U.card-1 by omega) ha
  have bm := cat_mono (Q:=Q) (Z:=Z) (show (no M U q).card ≤ U.card-1 by omega) hb
  convert ask_mem q am bm using 2 <;> omega

#print axioms value_split
end QueryDiscount
