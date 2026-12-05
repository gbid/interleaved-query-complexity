import QueryDeadlinePhysical
namespace QueryDiscount.EnvelopeContact
open Finset Cert
open scoped BigOperators

theorem earliest (N : ℕ) (f : ℕ→ℝ) :
    ∃j≤N,(∀k≤N,f j≤f k) ∧ ∀k<j,f j<f k := by
  classical
  let L := range (N+1)
  have lh : L.Nonempty := ⟨0,mem_range.mpr (by omega)⟩
  let opt := L.inf' lh f
  obtain ⟨i,hi,e⟩ := L.exists_mem_eq_inf' lh f
  have E : ∃i,i≤N ∧ f i=opt := ⟨i,Nat.le_of_lt_succ (mem_range.mp hi),e.symm⟩
  let j := Nat.find E
  obtain ⟨hj,eq⟩ := Nat.find_spec E
  have lo (k) (hk : k≤N) : opt≤f k := inf'_le f (mem_range.mpr (by omega : k<N+1))
  refine ⟨j,hj,fun k h => eq ▸ lo k h,?_⟩
  intro k hk
  have small : k≤N := le_trans hk.le hj
  apply lt_of_le_of_ne (eq ▸ lo k small)
  intro same
  have h := Nat.find_min E hk
  exact h ⟨small,same.symm.trans eq⟩

theorem left_contact {I : Type} [Fintype I] (N : ℕ) (v : I→ℕ→ℝ)
    (b : ℝ) (active : I→Prop) (live : ∃i,active i) (contact : I→ℕ→Prop)
    (inactive : ∀i,¬active i → ∀j,v i j=0)
    (shape : ∀i,active i → ∀j≤N,contact i j ∨
      (0<j ∧ j<N ∧ 2*v i j=v i (j-1)+v i (j+1))) :
    ∃j≤N,(∀k≤N,(∑i,v i j)-b*j≤(∑i,v i k)-b*k) ∧ ∃i,active i ∧ contact i j := by
  classical
  let f (j : ℕ) := (∑i,v i j)-b*j
  obtain ⟨j,hj,best,first⟩ := earliest N f
  refine ⟨j,hj,best,?_⟩
  by_contra miss
  have no (i) (ha : active i) : ¬contact i j := fun h => miss ⟨i,ha,h⟩
  obtain ⟨i,ha⟩ := live
  obtain ⟨jpos,jsmall,_⟩ := (shape i ha j hj).resolve_left (no i ha)
  have mid (i) : 2*v i j=v i (j-1)+v i (j+1) := by
    by_cases h : active i
    · exact ((shape i h j hj).resolve_left (no i h)).2.2
    · simp [inactive i h]
  have sums := sum_congr (s₁:=univ) rfl (fun i _ => mid i)
  rw [←mul_sum,sum_add_distrib] at sums
  have l := first (j-1) (by omega)
  have r := best (j+1) (by omega)
  have cast : ((j-1:ℕ):ℝ)=(j:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤j)];norm_num
  dsimp [f] at l r
  rw [cast] at l;push_cast at r
  linarith

variable {X Q Z I : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Z]
noncomputable def factor (M : Model X Q Z) (v : Finset X→ℕ→ℝ) (j : ℕ) (U : Finset X) :=
  localMass M U*Real.exp (v U j)
noncomputable def bound (M : Model X Q Z) (v : Finset X→ℕ→ℝ) (h : ℝ)
    (b j : ℕ) (S : Box X I) :=
  Real.exp (-h*j*b) * ∏i,factor M v j (S i)

theorem bound_eq (M : Model X Q Z) (v : Finset X→ℕ→ℝ) (h : ℝ)
    (b j : ℕ) (S : Box X I) :
    bound M v h b j S = mass M S * Real.exp ((∑i,v (S i) j)-(h*b)*j) := by
  simp only [bound,factor,mass,prod_mul_distrib,←Real.exp_sum]
  rw [mul_left_comm,←Real.exp_add]
  congr 2;ring

theorem recurse (M : Model X Q Z) (v : Finset X→ℕ→ℝ) (h : ℝ)
    (k j : ℕ) (S : Box X I) (i : I) (q : Q)
    (localEq : factor M v j (S i)=Real.exp (h*j)*
      (factor M v j ((S i).filter (fun x => M.test q x=true))+
       factor M v j ((S i).filter (fun x => M.test q x=false)))) :
    bound M v h k j (next M S (i,q) true)+bound M v h k j (next M S (i,q) false)
      = bound M v h (k+1) j S := by
  classical
  unfold bound next
  rw [prod_changed,prod_changed,←prod_erase_mul univ (fun i => factor M v j (S i)) (mem_univ i),localEq]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show -h*j*((k:ℝ)+1)=-h*j*k+ -(h*j) by ring,Real.exp_add,Real.exp_neg]
  field_simp [Real.exp_ne_zero (h*j)] <;> ring

/-- A common remaining price is matched by a query in one of the currently
unresolved rows. The resulting bound is on the physical finite certificate DP. -/
theorem physical_bound (M : Model X Q Z) (v : Finset X→ℕ→ℝ) (h : ℝ) (N : ℕ)
    (pos : ∀U j,0≤v U j)
    (settled : ∀U,known M U → ∀j,v U j=0)
    (shape : ∀U,¬known M U → ∀j≤N,
      (∃q,factor M v j U=Real.exp (h*j)*
        (factor M v j (U.filter (fun x => M.test q x=true))+
         factor M v j (U.filter (fun x => M.test q x=false)))) ∨
      (0<j ∧ j<N ∧ 2*v U j=v U (j-1)+v U (j+1))) :
    ∀k (S : Box X I) j,j≤N → Cert.value M k S≤bound M v h k j S := by
  classical
  intro k
  induction k with
  | zero =>
    intro S j hj;rw [bound_eq]
    change stop M S≤_
    apply (stop_bounds M S).2.trans
    apply le_mul_of_one_le_right (mass_pos M S)
    apply Real.one_le_exp
    simpa using sum_nonneg (s:=univ) (fun i _ => pos (S i) j)
  | succ k ih =>
    intro S j hj
    by_cases done : good M S
    · apply (base M _ S).trans
      rw [stop,if_pos done,bound_eq]
      exact mul_nonneg (mass_pos M S) (Real.exp_nonneg _)
    · have act : ∃i,¬known M (S i) := by simpa [good] using done
      let C (i : I) (r : ℕ) := ∃q,factor M v r (S i)=Real.exp (h*r)*
          (factor M v r ((S i).filter (fun x => M.test q x=true))+
           factor M v r ((S i).filter (fun x => M.test q x=false)))
      obtain ⟨r,hr,best,i,_,q,hq⟩ := left_contact N (fun i => v (S i)) (h*(k+1:ℕ))
        (fun i => ¬known M (S i)) act C (fun i hi => settled _ (not_not.mp hi))
        (fun i ai l hl => shape _ ai l hl)
      apply (Cert.split M k S (i,q)).trans
      apply (add_le_add (ih _ r hr) (ih _ r hr)).trans
      rw [recurse M v h k r S i q hq,bound_eq,bound_eq]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (best j hj)) (mass_pos _ _)

#print axioms left_contact
#print axioms physical_bound
end QueryDiscount.EnvelopeContact
