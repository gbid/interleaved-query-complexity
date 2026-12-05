import QueryFairProfiles
import Mathlib.Data.Finset.Sort
namespace QueryDiscount.Fair
open Finset
open scoped BigOperators
set_option maxRecDepth 10000
set_option maxHeartbeats 800000
def template (r : Bool) (x : X) : ℕ := if x.val<16 then 1 else if !r then 4 else if x.val<24 then 3 else if x.val<28 then 4 else 5
theorem quantile : ∀r (k : Fin 6) x,x.val<bound 242 r k → template r x≤k.val := by decide
theorem template_le : ∀r x,template r x≤5 := by decide

theorem ranked (d : X→ℕ) : ∃e : Equiv.Perm X,∀x,(e x).val+1≤∑y,if d y≤d x then 1 else 0 := by
  classical
  let code (x : X) := 32*d x+x.val
  have inj : Function.Injective code := by
    intro x y he;have hx := x.isLt;have hy := y.isLt
    apply Fin.ext;dsimp [code] at he;omega
  let u := univ.image code
  have sz : u.card=32 := by rw [show u=univ.image code from rfl,card_image_of_injective _ inj];simp [X]
  let key : X→u := fun x => ⟨code x,mem_image.mpr ⟨x,mem_univ _,rfl⟩⟩
  have onto : Function.Bijective key := by
    refine ⟨fun _ _ h => inj (congrArg Subtype.val h),?_⟩
    rintro ⟨y,hy⟩;obtain ⟨x,_,e⟩ := mem_image.mp hy
    exact ⟨x,Subtype.ext e⟩
  let iso := u.orderIsoOfFin sz
  let e := (Equiv.ofBijective key onto).trans iso.symm.toEquiv
  refine ⟨e,fun x => ?_⟩
  have mono {i j : X} (le : i≤j) : d (e.symm i)≤d (e.symm j) := by
    have order : code (e.symm i)≤code (e.symm j) := by
      have at_eq (y : X) : key (e.symm y)=iso y := by
        change (Equiv.ofBijective key onto) ((Equiv.ofBijective key onto).symm (iso y))=iso y
        exact Equiv.apply_symm_apply _ _
      exact show (key (e.symm i)).val≤(key (e.symm j)).val by
        rw [at_eq,at_eq];exact iso.monotone le
    have h₁ := (e.symm i).isLt;have h₂ := (e.symm j).isLt
    dsimp [code] at order;omega
  have t (i : X) (hi : i≤e x) : d (e.symm i)≤d x := by simpa using mono hi
  calc
    _ = ∑i : X,if i≤e x then 1 else 0 := (by decide : ∀j : X,j.val+1=∑i : X,if i≤j then 1 else 0) (e x)
    _ ≤ ∑i : X,if d (e.symm i)≤d x then 1 else 0 := by
      apply sum_le_sum;intro i _;by_cases hi : i≤e x
      · simp [hi,t i hi]
      · simp [hi]
    _ = _ := Equiv.sum_comp e.symm (fun y => if d y≤d x then 1 else 0)

theorem physical_quantile (T : Tree Q Bool) (ex : ∀x,T.output test x=ans x) :
    ∃ (r : Bool) (e : Equiv.Perm X),∀x,template r (e x)≤T.depth test x := by
  obtain ⟨r,h⟩ := physical_profiles T ex
  obtain ⟨e,he⟩ := ranked (T.depth test)
  refine ⟨r,e,fun x => ?_⟩
  by_cases small : T.depth test x<6
  · let k : Fin 6 := ⟨_,small⟩
    have q := (he x).trans (h k)
    exact quantile r k (e x) (by omega)
  · exact (template_le r _).trans (by omega)
#print axioms physical_quantile
end QueryDiscount.Fair
