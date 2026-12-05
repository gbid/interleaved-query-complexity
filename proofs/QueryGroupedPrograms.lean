import QueryGroupedPaths
import QueryAdversarialBudget
namespace QueryDiscount
open Finset
open scoped BigOperators
variable {X Q Z G R : Type} [Fintype G] [Fintype R]
variable {J : G → Type} [∀ g,Fintype (J g)]

noncomputable def cappedLottery (A : R → Tree Q Z) (p : R → ℝ)
    (pn : ∀ r,0≤p r) (norm : ∑ r,p r=1) (z : Z) (n b : ℕ) :
    Lottery (Fin n×Q) (Fin n→Z) where
  Coin := Fin n→R
  coins := univ
  prob r := ∏ i,p (r i)
  nonneg r := prod_nonneg (fun _ _ => pn _)
  normalized := by rw [←Fintype.prod_sum];simp [norm]
  policy r := (separate n (fun i => A (r i))).cut (fun _ => z) b

open Classical in
theorem realize_grouped (M : Model X Q Z) (A : R → Tree Q Z) (p : R → ℝ)
    (pn : ∀ r,0≤p r) (norm : ∑ r,p r=1) (z : Z) (n : ℕ) (budget : ℝ)
    (m : G → ℕ) (tag : G → X) (x : Fin n → X)
    (e : ((g : G) × Fin (m g)) ≃ Fin n)
    (tags : ∀ g i,x (e ⟨g,i⟩)=tag g)
    (seed : (g : G) → J g → R) (inj : ∀ g,Function.Injective (seed g))
    (good : ∀ g a,M.valid (tag g) ((A (seed g a)).output M.test (tag g))=true) :
    (∑ a : (g : G) → Fin (m g) → J g,
      if (∑ g, ∑ i,((A (seed g (a g i))).depth M.test (tag g):ℝ)) ≤ budget
      then ∏ g,∏ i,p (seed g (a g i)) else 0) ≤
    (cappedLottery A p pn norm z n ⌊budget⌋₊).mean (successAt (copies M (Fin n)) x) := by
  classical
  let encode (a : (g : G) → Fin (m g) → J g) (i : Fin n) :=
    seed (e.symm i).1 (a (e.symm i).1 (e.symm i).2)
  have ec (a : (g : G) → Fin (m g) → J g) (g i) : encode a (e ⟨g,i⟩)=seed g (a g i) := by
    exact congrArg (fun k : (g : G) × Fin (m g) => seed k.1 (a k.1 k.2)) (e.symm_apply_apply ⟨g,i⟩)
  have one : Function.Injective encode := by
    intro a b eq;funext g i
    apply inj g;simpa only [ec] using congrFun eq (e ⟨g,i⟩)
  let B := cappedLottery A p pn norm z n ⌊budget⌋₊
  let w (r : Fin n → R) := (∏ i,p (r i))*successAt (copies M (Fin n)) x (B.policy r)
  have nn (r : Fin n→R) : 0≤w r := by
    apply mul_nonneg (prod_nonneg fun _ _ => pn _)
    unfold successAt;split <;> norm_num
  change _ ≤ ∑ r,w r
  apply sum_le_sum_of_injOn encode one.injOn (fun _ _ => mem_univ _) _ (fun r _ _ => nn r)
  intro a _;split
  · rename_i fits
    let r := encode a
    let T := separate n (fun i => A (r i))
    have sum_cost : (∑ i,((A (r i)).depth M.test (x i):ℝ)) =
        ∑ g,∑ i,((A (seed g (a g i))).depth M.test (tag g):ℝ) := by
      rw [←e.sum_comp (fun i => ((A (r i)).depth M.test (x i):ℝ)),Fintype.sum_sigma]
      simp only [r,ec,tags]
    have cost : T.depth (copies M (Fin n)).test x ≤ ⌊budget⌋₊ := by
      apply Nat.le_floor;rw [show T.depth _ x = _ from separate_depth M n _ x,Nat.cast_sum,sum_cost]
      exact fits
    have correct : (copies M (Fin n)).valid x ((B.policy r).output (copies M (Fin n)).test x)=true := by
      change (copies M (Fin n)).valid x ((T.cut (fun _ => z) ⌊budget⌋₊).output _ x)=true
      rw [cut_output _ _ _ _ _ cost,show T.output _ x = _ from separate_output M n _ x]
      simp only [copies,decide_eq_true_eq]
      intro i;obtain ⟨⟨g,i⟩,rfl⟩ := e.surjective i
      simpa only [r,ec,tags] using good g (a g i)
    change _ ≤ (∏ i,p (r i))*successAt _ x (B.policy r)
    rw [successAt,if_pos correct,mul_one,←e.prod_comp (fun i => p (r i)),Fintype.prod_sigma]
    simp only [r,ec,le_refl]
  · exact nn _
#print axioms realize_grouped
end QueryDiscount
