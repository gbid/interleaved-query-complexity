import QueryExponentPrograms
import QueryEnvelope
import QueryTiltLaw

namespace QueryDiscount
open Finset
open scoped BigOperators
variable {X Q Z : Type} [Fintype X]

def achievable (M : Model X Q Z) (t : ℝ) (n : ℕ) : Set ℝ :=
  {u | ∃ T : Tree (Fin n × Q) (Fin n → Z),
    (∀ x,(T.depth (copies M (Fin n)).test x:ℝ) ≤ t*n) ∧
    successMass (copies M (Fin n)) (blocks (univ:Finset X) n) T = u}

noncomputable def bestSuccess (M : Model X Q Z) (t : ℝ) (n : ℕ) := sSup (achievable M t n)

theorem upper_one (M : Model X Q Z) (norm : ∑ x,M.mass x = 1) (t : ℝ) (n : ℕ) : BddAbove (achievable M t n) := by
  refine ⟨1,?_⟩;intro u hu
  obtain ⟨T,_,rfl⟩ := hu
  calc
    _ ≤ ∑ x ∈ blocks (univ:Finset X) n,(copies M (Fin n)).mass x := by
      apply sum_le_sum;intro x _;unfold accepted;split <;> simp [Model.nonneg]
    _ = _ := by
      change ∑ x ∈ Fintype.piFinset (fun _ : Fin n => (univ : Finset X)),∏ i,M.mass (x i) = 1
      rw [←prod_univ_sum];simp [norm]

theorem achieved_nonempty (M : Model X Q Z) (z : Z) {t : ℝ} (tp : 0 ≤ t) (n : ℕ) :
    (achievable M t n).Nonempty := by
  refine ⟨_,.leaf (fun _ => z),?_,rfl⟩
  intro x; simp [Tree.depth,mul_nonneg tp (Nat.cast_nonneg n)]

theorem positive_guess (M : Model X Q Z) (norm : ∑ x,M.mass x = 1) (total : ∀ x,∃ z,M.valid x z=true) :
    ∃ z,0 < ∑ x,accepted M (.leaf z) x := by
  classical
  have some : ∃ x,0<M.mass x := by
    by_contra! h
    have le := sum_nonpos (s:=univ) (fun x _ => h x)
    linarith
  obtain ⟨x,hx⟩ := some
  obtain ⟨z,hz⟩ := total x
  have le := single_le_sum (s:=univ) (f:=accepted M (.leaf z)) (fun y _ => by
    unfold accepted;split <;> simp [Model.nonneg]) (mem_univ x)
  exact ⟨z,hx.trans_le (by simpa [accepted,Tree.output,hz] using le)⟩

theorem mix_slopes {a b s : ℝ} (ha : 0 ≤ a) (hb : s=0 ∨ b≤0) :
    ∃ θ : ℝ, 0≤θ ∧ θ≤1 ∧ 0≤θ*a+(1-θ)*b ∧ (s=0 ∨ θ*a+(1-θ)*b=0) := by
  rcases hb with zero|bb
  · exact ⟨1,by norm_num,le_rfl,by simpa,Or.inl zero⟩
  rcases ha.eq_or_lt with za|pa
  · exact ⟨1,by norm_num,le_rfl,by simpa,Or.inr (by simp [←za])⟩
  have pos : 0<a-b := by linarith
  have eq : (-b)/(a-b)*a+(1-(-b)/(a-b))*b=0 := by field_simp;ring
  exact ⟨_,div_nonneg (by linarith) pos.le,(div_le_one₀ pos).mpr (by linarith),eq.ge,Or.inr eq⟩

variable [Fintype Q] [Fintype Z] [Nonempty Z]
theorem best_discount (M : Model X Q Z) (t : ℝ) (tp : 0≤t) (s : ℝ) (sp : 0≤s) (n : ℕ) :
    bestSuccess M t n ≤ envelope M univ t s ^ n := by
  apply csSup_le (achieved_nonempty M (Classical.choice ‹Nonempty Z›) tp n)
  intro u hu
  obtain ⟨T,budget,rfl⟩ := hu
  rw [capped _ _ T (t*n) (fun x _ => budget x),envelope_formula,mul_pow]
  apply (fast_score _ _ _ _ _ sp).trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have le := tensor_bound M (Real.exp_nonneg (-s)) (Real.exp_le_one_iff.mpr (by linarith)) T
    (fun _ : Fin n => (univ:Finset X))
  simpa only [blocks,prod_const,card_univ,Fintype.card_fin] using le

theorem mixed_atoms (M : Model X Q Z) (norm : ∑ x,M.mass x = 1) (t s H : ℝ)
    (tp : 0 ≤ t) (sp : 0 ≤ s) (hp : 0 < H) (A B : Tree Q Z) (θ : ℝ) (θp : 0≤θ) (θl : θ≤1)
    (ea : tilted M univ A t s=H) (eb : tilted M univ B t s=H)
    (lo : 0≤θ*slopeSum M univ A t s+(1-θ)*slopeSum M univ B t s)
    (act : s=0 ∨ θ*slopeSum M univ A t s+(1-θ)*slopeSum M univ B t s=0) :
    ∃ (C : ℝ) (D : ℕ),0<C ∧ ∀ n : ℕ,0<n → H^n ≤ (n+1:ℝ)^D*C*bestSuccess M t n := by
  classical
  let T (b : Bool) := if b then A else B
  let w (b : Bool) := if b then θ else 1-θ
  have wp (b : Bool) : 0≤w b := by cases b <;> simp [w] <;> linarith
  have wn : ∑ b,w b = 1 := by simp [w]
  let a (j : Bool × X) := w j.1 * accepted M (T j.1) j.2
  let d (j : Bool × X) := (T j.1).depth M.test j.2
  have an (j) : 0 ≤ a j := by
    apply mul_nonneg (wp _);unfold accepted;split <;> simp [Model.nonneg]
  have avg (g : Bool → X → ℝ) :
      ∑ j : Bool×X,w j.1*g j.1 j.2 = θ*(∑ x,g true x)+(1-θ)*(∑ x,g false x) := by
    rw [Fintype.sum_prod_type];simp [w,←mul_sum,add_comm]
  have e : ∑ j,a j*Real.exp (s*(t-d j))=H := by
    simp only [a,mul_assoc]
    rw [avg (fun b x => accepted M (T b) x * Real.exp (s*(t-(T b).depth M.test x)))]
    change θ*tilted M univ A t s+(1-θ)*tilted M univ B t s = H
    rw [ea,eb];ring
  have moments : ∑ j,a j*Real.exp (s*(t-d j))*(t-d j) =
      θ*slopeSum M univ A t s+(1-θ)*slopeSum M univ B t s := by
    simp only [a,mul_assoc]
    exact avg (fun b x => accepted M (T b) x * (Real.exp (s*(t-(T b).depth M.test x))*(t-(T b).depth M.test x))) |>.trans
      (by simp [slopeSum,T,mul_assoc])
  obtain ⟨C,c,law⟩ := QueryTypes.finite_tilt a an d sp hp e (moments ▸ lo) (moments ▸ act)
  let S := QueryTypes.positiveAtoms a
  refine ⟨C,S.card,c,?_⟩
  have ok (i : S) : M.valid i.val.2 ((T i.val.1).output M.test i.val.2)=true := by
    by_contra fail
    have pos := (mem_filter.mp i.property).2
    change 0 < w i.val.1 * accepted M (T i.val.1) i.val.2 at pos
    simp [accepted,fail] at pos
  intro n np
  let z := Classical.choice ‹Nonempty Z›
  let P (r : Fin n → Bool) := (separate n (fun i => T (r i))).cut (fun _ => z) ⌊t*n⌋₊
  let v (r : Fin n → Bool) := ∏ i,w (r i)
  have run := realize_atoms (I:=S) M univ univ w wp T (fun i => i.val.1) (fun i => i.val.2)
    (fun _ _ eq => Subtype.ext eq) (fun _ => mem_univ _) (fun _ => mem_univ _) ok z n tp
  have compare : (∑ x : Fin n → S,if (∑i,(d (x i).val:ℝ)) ≤ t*n then ∏i,a (x i).val else 0) ≤
      ∑ r ∈ blocks (univ:Finset Bool) n, v r*successMass (copies M (Fin n)) (blocks (univ:Finset X) n) (P r) := by
    apply le_trans _ run
    apply sum_le_sum;intro x _;split
    · apply le_of_eq;apply prod_congr rfl;intro i _;simp [a,accepted,ok]
    · exact le_rfl
  have qnorm : ∑ r ∈ blocks (univ:Finset Bool) n,v r=1 := by
    change ∑ r ∈ Fintype.piFinset (fun _ : Fin n => (univ:Finset Bool)),∏ i,w (r i) = 1
    rw [←prod_univ_sum];simp [w]
  have upper (r : Fin n → Bool) :
      successMass (copies M (Fin n)) (blocks (univ:Finset X) n) (P r) ≤ bestSuccess M t n :=
    le_csSup (upper_one M norm t n)
      (show _ ∈ achievable M t n from ⟨P r,fun x => (Nat.cast_le.mpr (cut_depth _ _ _ _ _)).trans (Nat.floor_le (mul_nonneg tp (Nat.cast_nonneg n))),rfl⟩)
  have lep := sum_le_sum (s:=blocks (univ:Finset Bool) n) (fun r _ => mul_le_mul_of_nonneg_left (upper r)
    (show 0≤ v r from prod_nonneg (fun _ _ => wp _)))
  rw [←sum_mul,qnorm,one_mul] at lep
  apply (law n np).trans
  exact mul_le_mul_of_nonneg_left (compare.trans lep) (by positivity)

#print axioms mixed_atoms
end QueryDiscount
