import QueryExponentBounds
namespace QueryDiscount.Cert
open Finset
open scoped BigOperators
variable {X Q Z I : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Z]
abbrev Box (X I : Type) := I→Finset X
def localMass (M : Model X Q Z) (U : Finset X) := ∑x∈U,M.mass x
def mass (M : Model X Q Z) (S : Box X I) := ∏i,localMass M (S i)
def known (M : Model X Q Z) (U : Finset X) := ∃z,∀x∈U,M.valid x z=true
def good (M : Model X Q Z) (S : Box X I) := ∀i,known M (S i)
noncomputable def stop (M : Model X Q Z) (S : Box X I) := by classical exact if good M S then 0 else mass M S
def next (M : Model X Q Z) (S : Box X I) (j : I×Q) (b : Bool) :=
  Function.update S j.1 ((S j.1).filter (fun x => M.test j.2 x=b))
noncomputable def value (M : Model X Q Z) : ℕ→Box X I→ℝ
  | 0,S => stop M S
  | k+1,S => (univ : Finset (Option (I×Q))).inf' univ_nonempty (fun a =>
      match a with
      | none => stop M S
      | some j => value M k (next M S j true)+value M k (next M S j false))
theorem base (M : Model X Q Z) (k) (S : Box X I) : value M k S≤stop M S := by
  cases k with
  | zero => rfl
  | succ k => exact inf'_le _ (mem_univ (none : Option (I×Q)))
theorem split (M : Model X Q Z) (k) (S : Box X I) (j : I×Q) :
    value M (k+1) S≤value M k (next M S j true)+value M k (next M S j false) := by
  exact inf'_le _ (mem_univ (some j))
theorem floor_value (M : Model X Q Z) (k) (S : Box X I) {a : ℝ} (leaf : a≤stop M S)
    (queries : ∀j,a≤value M k (next M S j true)+value M k (next M S j false)) :
    a≤value M (k+1) S := by
  apply le_inf';intro v _;cases v with
  | none => exact leaf
  | some j => exact queries j
theorem mass_pos (M : Model X Q Z) (S : Box X I) : 0≤mass M S :=
  prod_nonneg (fun _ _ => sum_nonneg (fun x _ => M.nonneg x))
theorem stop_bounds (M : Model X Q Z) (S : Box X I) : 0≤stop M S ∧ stop M S≤mass M S := by
  unfold stop;split <;> simp [mass_pos]
theorem bounds (M : Model X Q Z) (k) (S : Box X I) : 0≤value M k S ∧ value M k S≤mass M S := by
  refine ⟨?_,(base M k S).trans (stop_bounds M S).2⟩
  induction k generalizing S with
  | zero => exact (stop_bounds M S).1
  | succ k ih => exact floor_value M k S (stop_bounds M S).1 (fun j => add_nonneg (ih _) (ih _))
theorem mono (M : Model X Q Z) (k) (S : Box X I) : value M (k+1) S≤value M k S := by
  induction k generalizing S with
  | zero => exact base M 1 S
  | succ k ih => exact floor_value M k S (base _ _ _) (fun j => (split M _ S j).trans (add_le_add (ih _) (ih _)))
theorem antitone (M : Model X Q Z) (S : Box X I) : Antitone (fun k => value M k S) := antitone_nat_of_succ_le (fun k => mono M k S)

theorem mass_split (M : Model X Q Z) (S : Box X I) (j : I×Q) :
    mass M (next M S j true)+mass M (next M S j false)=mass M S := by
  classical
  unfold mass next;rw [prod_changed,prod_changed,←mul_add,←prod_erase_mul univ (fun i => localMass M (S i)) (mem_univ j.1)]
  congr 1;unfold localMass
  simpa only [Bool.eq_false_iff] using sum_filter_add_sum_filter_not (S j.1) (fun x => M.test j.2 x=true) M.mass

theorem choice (M : Model X Q Z) (k) (S : Box X I) :
    value M (k+1) S=stop M S ∨ ∃j,value M (k+1) S=value M k (next M S j true)+value M k (next M S j false) := by
  obtain ⟨a,_,h⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset (Option (I×Q))).Nonempty)
    (fun a => match a with | none => stop M S | some j => value M k (next M S j true)+value M k (next M S j false))
  cases a with
  | none => exact Or.inl h
  | some j => exact Or.inr ⟨j,h⟩
end QueryDiscount.Cert
