import QueryEntropyDepth
import QueryRiskMoment

namespace QueryDiscount.EntropyPhysicalDepth
open Finset Cert GridRecursion EntropyTree EntropyUnfold EntropyDepth RiskMoment
variable {X Q Z : Type} [Fintype Q] [Fintype Z] [Nonempty Z] (M : Model X Q Z)

theorem achieving {U G} (H : Represents M U G) :
    ∃T : Tree Q Z,Exact M U T ∧ ∀x∈U,T.depth M.test x≤depth G := by
  induction H with
  | leaf k =>
    obtain ⟨z,h⟩ := k
    exact ⟨.leaf z,h,fun _ _ => le_rfl⟩
  | @ask U z n e g childrep ih =>
    classical
    obtain ⟨a,_,eq⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a : Fin (n+1) => max (depth (g a true)) (depth (g a false)))
    obtain ⟨Y,ye,yd⟩ := ih a true
    obtain ⟨N,ne,nd⟩ := ih a false
    refine ⟨.ask (e a).val Y N,?_,?_⟩
    · intro x hx
      cases h : M.test (e a).val x
      · simpa [Tree.output,h] using ne x (mem_filter.mpr ⟨hx,h⟩)
      · simpa [Tree.output,h] using ye x (mem_filter.mpr ⟨hx,h⟩)
    · intro x hx
      cases h : M.test (e a).val x
      · have d := nd x (mem_filter.mpr ⟨hx,h⟩)
        simp only [Tree.depth,h,Bool.false_eq_true,if_false,depth,eq];omega
      · have d := yd x (mem_filter.mpr ⟨hx,h⟩)
        simp only [Tree.depth,h,if_true,depth,eq];omega

theorem lower (T : Tree Q Z) {U G} (H : Represents M U G) (exactT : Exact M U T) (b : ℕ)
    (fit : ∀x∈U,T.depth M.test x≤b) : depth G≤b := by
  induction T generalizing U G b with
  | leaf answer =>
    cases H with
    | leaf => simp [depth]
    | ask z => exact False.elim (z ⟨answer,exactT⟩)
  | ask a Y N iy ino =>
    cases H with
    | leaf => simp [depth]
    | @ask U z n e g childrep =>
      classical
      have ux : U.Nonempty := by
        by_contra no
        have empty := not_nonempty_iff_eq_empty.mp no
        exact z ⟨Classical.choice ‹Nonempty Z›,by simp [empty]⟩
      obtain ⟨x,hx⟩ := ux
      have bp : 0<b := by have f := fit x hx;simp only [Tree.depth] at f;omega
      let U' (d : Bool) := child M U a d
      have branches (d : Bool) (x : X) (hx : x∈U' d) :
          M.valid x ((if d then Y else N).output M.test x)=true ∧ (if d then Y else N).depth M.test x≤b-1 := by
        obtain ⟨hu,hy⟩ := mem_filter.mp hx
        have val := exactT x hu
        have byDepth := fit x hu
        cases d <;> simp [Tree.output,Tree.depth,hy] at val byDepth ⊢ <;> exact ⟨val,by omega⟩
      by_cases good : ∀d,(U' d).card<U.card
      · obtain ⟨i,hi⟩ := e.surjective (⟨a,good⟩ : Action M U)
        have eq : (e i).val=a := congrArg Subtype.val hi
        have childH (d) : Represents M (U' d) (g i d) := by simpa [U',eq] using childrep i d
        have y := iy (childH true) (fun x h => (branches true x h).1) (b-1) (fun x h => (branches true x h).2)
        have n' := ino (childH false) (fun x h => (branches false x h).1) (b-1) (fun x h => (branches false x h).2)
        have le := Finset.inf'_le (s:=Finset.univ) (fun j => max (depth (g j true)) (depth (g j false))) (mem_univ i)
        change 1+_≤b;omega
      · push_neg at good
        obtain ⟨d,h⟩ := good
        have eq : U' d=U := eq_of_subset_of_card_le (filter_subset ..) h
        have H' : Represents M (U' d) (.node n (fun i => EntropyActions.nom M U (e i)) g) := by
          rw [eq];exact Represents.ask z n e g childrep
        cases d
        · have dd := ino H' (fun x h => (branches false x h).1) (b-1) (fun x h => (branches false x h).2)
          omega
        · have dd := iy H' (fun x h => (branches true x h).1) (b-1) (fun x h => (branches true x h).2)
          omega

#print axioms achieving
#print axioms lower
end QueryDiscount.EntropyPhysicalDepth
