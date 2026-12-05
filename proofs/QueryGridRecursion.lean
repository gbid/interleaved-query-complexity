import QueryGridMinorant

namespace QueryDiscount.GridRecursion
open Finset Cert EnvelopeContact GridMinorant
open scoped BigOperators
variable {X Q Z : Type} [Fintype Q] [Fintype Z]

def child (M : Model X Q Z) (U : Finset X) (q : Q) (b : Bool) :=
  U.filter (fun x => M.test q x=b)

def Action (M : Model X Q Z) (U : Finset X) :=
  {q : Q // ∀ b : Bool, (child M U q b).card < U.card}

noncomputable instance (M : Model X Q Z) (U : Finset X) : Fintype (Action M U) := by
  classical
  unfold Action
  infer_instance

abbrev Previous (U : Finset X) := (V : Finset X) → V.card < U.card → ℕ → ℝ

noncomputable def target (M : Model X Q Z) (mesh : ℝ) (U : Finset X) (prev : Previous U)
    (j : ℕ) (a : Action M U) : ℝ :=
  mesh*j + Real.log (((localMass M (child M U a.val true))*Real.exp (prev _ (a.property true) j)
    + (localMass M (child M U a.val false))*Real.exp (prev _ (a.property false) j)) / localMass M U)

open Classical in
noncomputable def step (M : Model X Q Z) (mesh : ℝ) (N : ℕ) (U : Finset X) (prev : Previous U) : ℕ → ℝ :=
  if known M U then fun _ => 0 else
    if _live : Nonempty (Action M U) then
      hull N (fun j => univ.inf' (univ_nonempty (α:=Action M U)) (target M mesh U prev j))
    else fun _ => 0

noncomputable def profile (M : Model X Q Z) (mesh : ℝ) (N : ℕ) : Finset X → ℕ → ℝ :=
  (measure (fun U : Finset X => U.card)).wf.fix (fun U prev => step M mesh N U prev)

theorem profile_eq (M : Model X Q Z) (mesh : ℝ) (N : ℕ) (U : Finset X) :
    profile M mesh N U = step M mesh N U (fun V _ => profile M mesh N V) := by
  unfold profile
  rw [WellFounded.fix_eq]
  rfl

theorem mass_partition (M : Model X Q Z) (U : Finset X) (q : Q) :
    localMass M (child M U q true)+localMass M (child M U q false)=localMass M U := by
  unfold localMass child
  simpa only [Bool.eq_false_iff] using sum_filter_add_sum_filter_not U (fun x => M.test q x=true) M.mass

theorem positive_mass (M : Model X Q Z) (positive : ∀x,0<M.mass x) {U : Finset X}
    (a : Action M U) : 0 < localMass M U := by
  have hc := a.property true
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0<U.card)
  exact sum_pos' (fun y _ => M.nonneg y) ⟨x,hx,positive x⟩

theorem target_nonneg (M : Model X Q Z) (positive : ∀x,0<M.mass x) {mesh : ℝ} (hm : 0≤mesh)
    (U : Finset X) (prev : Previous U) (hp : ∀V hv j,0 ≤ prev V hv j)
    (j : ℕ) (a : Action M U) : 0 ≤ target M mesh U prev j a := by
  have h (b : Bool) := le_mul_of_one_le_right
    (show 0≤localMass M (child M U a.val b) from sum_nonneg (fun x _ => M.nonneg x))
    (Real.one_le_exp (hp _ (a.property b) j))
  apply add_nonneg (mul_nonneg hm (Nat.cast_nonneg _))
  apply Real.log_nonneg
  apply (one_le_div (positive_mass M positive a)).mpr
  rw [←mass_partition M U a.val]
  exact add_le_add (h true) (h false)

theorem profile_nonneg (M : Model X Q Z) (positive : ∀x,0<M.mass x) {mesh : ℝ} (hm : 0≤mesh) (N : ℕ)
    (U : Finset X) : ∀ j, 0 ≤ profile M mesh N U j := by
  induction U using (measure (fun U : Finset X => U.card)).wf.induction with
  | h U ih =>
    rw [profile_eq]
    classical
    unfold step
    split
    · simp
    · split
      · intro j
        apply GridMinorant.nonneg _ j
        intro k hk
        exact le_inf' _ _ (fun a _ => target_nonneg M positive hm U _ (fun V hv => ih V hv) k a)
      · simp

theorem strict_shape (M : Model X Q Z) (positive : ∀x,0<M.mass x)
    (exhaustive : ∀U,¬known M U → Nonempty (Action M U)) {mesh : ℝ} (hm : 0≤mesh)
    (N : ℕ) (U : Finset X) (hu : ¬known M U) (j : ℕ) (hj : j≤N) :
    (∃a : Action M U, factor M (profile M mesh N) j U=Real.exp (mesh*j)*
      (factor M (profile M mesh N) j (child M U a.val true)+
       factor M (profile M mesh N) j (child M U a.val false))) ∨
    (0<j ∧ j<N ∧ 2*profile M mesh N U j=profile M mesh N U (j-1)+profile M mesh N U (j+1)) := by
  classical
  let prev : Previous U := fun V _ => profile M mesh N V
  let _ : Nonempty (Action M U) := exhaustive U hu
  let f (k : ℕ) := univ.inf' (univ_nonempty (α:=Action M U)) (target M mesh U prev k)
  have r : profile M mesh N U=hull N f := by
    rw [profile_eq]; simp [step,hu,show Nonempty (Action M U) from inferInstance,f,prev]
  have hn (k : ℕ) (_ : k≤N) : 0 ≤ f k := le_inf' _ _ (fun a _ =>
    target_nonneg M positive hm U prev (fun V _ => profile_nonneg M positive hm N V) k a)
  rcases contact hn j hj with eq | mid
  · left
    obtain ⟨a,_,he⟩ := univ.exists_mem_eq_inf' (univ_nonempty (α:=Action M U)) (target M mesh U prev j)
    have val : profile M mesh N U j=target M mesh U prev j a := (congrFun r j).trans (eq.trans he)
    refine ⟨a,?_⟩
    have mp := positive_mass M positive a
    let g (b : Bool) := factor M (profile M mesh N) j (child M U a.val b)
    have lower (b : Bool) : localMass M (child M U a.val b) ≤ g b :=
      le_mul_of_one_le_right (sum_nonneg (fun x _ => M.nonneg x))
        (Real.one_le_exp (profile_nonneg M positive hm N _ j))
    have gp : 0 < g true + g false := mp.trans_le ((mass_partition M U a.val).symm.le.trans (add_le_add (lower _) (lower _)))
    change localMass M U*Real.exp (profile M mesh N U j)=Real.exp (mesh*j)*(g true+g false)
    rw [val]
    change localMass M U*Real.exp (mesh*j+Real.log ((g true+g false)/localMass M U))=_
    rw [Real.exp_add,Real.exp_log (div_pos gp mp)]
    field_simp [mp.ne']
  · exact Or.inr (by simpa only [r] using mid)


theorem physical {I : Type} [Fintype I] [DecidableEq I] (M : Model X Q Z)
    (positive : ∀x,0<M.mass x) (exhaustive : ∀U,¬known M U → Nonempty (Action M U))
    {mesh : ℝ} (hm : 0≤mesh) (N k : ℕ) (S : Box X I) (j : ℕ) (hj : j≤N) :
    Cert.value M k S ≤ EnvelopeContact.bound M (profile M mesh N) mesh k j S := by
  classical
  apply physical_bound M _ mesh N (profile_nonneg M positive hm N) _ _ k S j hj
  · intro U hu j
    rw [profile_eq]
    simp [step,hu]
  · intro U hu k hk
    exact (strict_shape M positive exhaustive hm N U hu k hk).imp_left
      (fun ⟨a,eq⟩ => ⟨a.val,eq⟩)

#print axioms physical
end QueryDiscount.GridRecursion
