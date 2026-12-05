import QueryThreeLimits

namespace QueryDiscount
open Finset
open scoped BigOperators
variable {X Q Z R I : Type} [Fintype I]

open Classical in
theorem realize_atoms (M : Model X Q Z) (U : Finset X) (W : Finset R) (w : R → ℝ)
    (wn : ∀ r,0 ≤ w r) (A : R → Tree Q Z) (seed : I → R) (input : I → X)
    (inj : Function.Injective (fun i => (seed i,input i))) (seeds : ∀ i,seed i ∈ W)
    (inputs : ∀ i,input i ∈ U) (good : ∀ i,M.valid (input i) ((A (seed i)).output M.test (input i)) = true)
    (z : Z) (n : ℕ) {t : ℝ} (tp : 0 ≤ t) :
    let b := ⌊t*n⌋₊
    let T := fun r : Fin n → R => (separate n (fun i => A (r i))).cut (fun _ => z) b
    (∑ a : Fin n → I, if (∑ i,((A (seed (a i))).depth M.test (input (a i)):ℝ)) ≤ t*n
      then ∏ i,w (seed (a i))*M.mass (input (a i)) else 0) ≤
    ∑ r ∈ blocks W n,(∏ i,w (r i))*successMass (copies M (Fin n)) (blocks U n) (T r) := by
  classical
  intro b T
  let encode (a : Fin n → I) : (Fin n → R) × (Fin n → X) := (fun i => seed (a i),fun i => input (a i))
  have one : Function.Injective encode := by
    intro a b eq
    funext i;apply inj
    exact Prod.ext (congrFun (congrArg Prod.fst eq) i) (congrFun (congrArg Prod.snd eq) i)
  let weight (p : (Fin n → R) × (Fin n → X)) := (∏ i,w (p.1 i))*accepted (copies M (Fin n)) (T p.1) p.2
  have non (p) : 0 ≤ weight p := by
    apply mul_nonneg (prod_nonneg fun i _ => wn _)
    unfold accepted;split <;> simp [Model.nonneg]
  have point (a : Fin n → I) :
      (if (∑ i,((A (seed (a i))).depth M.test (input (a i)):ℝ)) ≤ t*n
      then ∏ i,w (seed (a i))*M.mass (input (a i)) else 0) ≤ weight (encode a) := by
    split
    · rename_i fits
      let r := (encode a).1
      let x := (encode a).2
      let C := separate n (fun i => A (r i))
      have bd : C.depth (copies M (Fin n)).test x ≤ b := by
        apply Nat.le_floor
        rw [show C.depth (copies M (Fin n)).test x = _ from separate_depth M n _ x,Nat.cast_sum]
        exact fits
      have out := cut_output (copies M (Fin n)).test (fun _ => z) b C x bd
      rw [show C.output (copies M (Fin n)).test x = _ from separate_output M n _ x] at out
      have correct : (copies M (Fin n)).valid x ((T r).output (copies M (Fin n)).test x) = true := by
        rw [show (T r).output (copies M (Fin n)).test x = _ from out]
        simp only [copies,decide_eq_true_eq];exact fun i => good (a i)
      change _ ≤ (∏ i,w (r i))*accepted (copies M (Fin n)) (T r) x
      rw [accepted,if_pos correct,prod_mul_distrib]
      exact le_rfl
    · exact non _
  calc
    _ ≤ ∑ e ∈ blocks W n ×ˢ blocks U n,weight e := by
      apply sum_le_sum_of_injOn encode one.injOn _ (fun a _ => point a) (fun p _ _ => non p)
      intro e he
      obtain ⟨a,_,rfl⟩ := mem_image.mp he
      exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => seeds _),Fintype.mem_piFinset.mpr (fun i => inputs _)⟩
    _ = _ := by
      rw [sum_product];apply sum_congr rfl;intro r _
      rw [successMass,mul_sum]

#print axioms realize_atoms
end QueryDiscount
