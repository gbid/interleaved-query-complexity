import QueryEntropyFlow
namespace QueryDiscount.EntropyTree
open Finset EntropyFlow
open scoped BigOperators

inductive Game where
  | done
  | node (n : ℕ) (p : Fin (n+1) → Bool → ℝ) (child : Fin (n+1) → Bool → Game)

def Nominal : Game → Prop
  | .done => True
  | .node _ p kids => ∀a, (∀b,0<p a b) ∧ (∑b,p a b=1) ∧ ∀b, Nominal (kids a b)

def Robust : Game → ℝ → ℝ → Prop
  | .done,w,c => w=0 ∧ 0≤c
  | .node _ p kids,w,c => 0≤w ∧ 0≤c ∧ ∀a,∃q v k : Bool→ℝ,
      (∀b,0≤q b) ∧ (∑b,q b=1) ∧
      (∀b,0<q b → Robust (kids a b) (v b) (k b)) ∧
      w≤1+∑b,q b*v b ∧ (∑b,q b*(Real.log (q b/p a b)+k b))≤c

def Flow : Game → ℝ → ℝ → ℝ → Prop
  | .done,r,w,c => 0≤r ∧ w=0 ∧ 0≤c
  | .node _ p kids,r,w,c => 0≤r ∧ 0≤w ∧ 0≤c ∧ ∀a,∃z v k : Bool→ℝ,
      (∑b,z b=r) ∧ (∀b,Flow (kids a b) (z b) (v b) (k b)) ∧
      w≤r+∑b,v b ∧ (∑b,(term (p a b) r (z b)+k b))≤c

theorem signs {G r w c} (h : Flow G r w c) : 0≤r ∧ 0≤w ∧ 0≤c := by
  cases G with
  | done => exact ⟨h.1,h.2.1.ge,h.2.2⟩
  | node _ _ _ => exact ⟨h.1,h.2.1,h.2.2.1⟩

theorem zero (G : Game) : Flow G 0 0 0 := by
  induction G with
  | done => exact ⟨le_rfl,rfl,le_rfl⟩
  | node n p kids ih =>
    refine ⟨le_rfl,le_rfl,le_rfl,fun a => ⟨fun _ => 0,fun _ => 0,fun _ => 0,by simp,ih a,by simp,?_⟩⟩
    simp [term]

theorem dead {G r w c} (h : Flow G r w c) (hr : r=0) : w=0 := by
  subst r
  induction G generalizing w c with
  | done => exact h.2.1
  | node n p kids ih =>
    obtain ⟨z,v,k,zn,hkids,hw,_⟩ := h.2.2.2 0
    have e (b) : z b=0 := le_antisymm (zn ▸ single_le_sum (s:=univ) (fun b _ => (signs (hkids b)).1) (mem_univ b)) (signs (hkids b)).1
    have vzero (b) : v b=0 := ih 0 b (e b ▸ hkids b)
    simpa [vzero] using le_antisymm hw (by simpa [vzero] using h.2.1)

theorem scale (G : Game) (hp : Nominal G) {r w c : ℝ} (rp : 0≤r)
    (h : Robust G w c) : Flow G r (r*w) (r*c) := by
  induction G generalizing r w c with
  | done => exact ⟨rp,by rw [h.1,mul_zero],mul_nonneg rp h.2⟩
  | node n p kids ih =>
    refine ⟨rp,mul_nonneg rp h.1,mul_nonneg rp h.2.1,?_⟩
    intro a
    obtain ⟨q,v,k,qp,qn,child,work,entropy⟩ := h.2.2 a
    refine ⟨fun b => r*q b,fun b => (r*q b)*v b,fun b => (r*q b)*k b,by rw [←mul_sum,qn,mul_one],?_,?_,?_⟩
    · intro b
      rcases (qp b).eq_or_lt with z | pos
      · simpa [←z] using zero (kids a b)
      · exact ih a b ((hp a).2.2 b) (mul_nonneg rp (qp b)) (child b pos)
    · simpa only [mul_add,mul_one,mul_sum,←mul_assoc] using mul_le_mul_of_nonneg_left work rp
    · by_cases rr : r=0
      · simp [rr,term]
      · have row (b) : term (p a b) r (r*q b)+(r*q b)*k b = r*(q b*(Real.log (q b/p a b)+k b)) := by
          rw [normalized (lt_of_le_of_ne rp (Ne.symm rr)) ((hp a).1 b) (qp b)];ring
        simp_rw [row,←mul_sum]
        exact mul_le_mul_of_nonneg_left entropy rp

theorem divide (G : Game) (hp : Nominal G) {r w c : ℝ} (rp : 0<r)
    (h : Flow G r w c) : Robust G (w/r) (c/r) := by
  induction G generalizing r w c with
  | done => exact ⟨by rw [h.2.1,zero_div],div_nonneg h.2.2 rp.le⟩
  | node n p kids ih =>
    refine ⟨div_nonneg h.2.1 rp.le,div_nonneg h.2.2.1 rp.le,?_⟩
    intro a
    obtain ⟨z,v,k,zn,child,work,entropy⟩ := h.2.2.2 a
    let q (b : Bool) := z b/r
    have zp (b) := (signs (child b)).1
    have qp (b) : 0≤q b := div_nonneg (zp b) rp.le
    have rq (b) : r*q b=z b := by dsimp [q];field_simp
    refine ⟨q,fun b => v b/z b,fun b => k b/z b,qp,?_,?_,?_,?_⟩
    · change (∑b,z b/r)=1
      rw [←sum_div,zn,div_self rp.ne']
    · intro b pos
      exact ih a b ((hp a).2.2 b) (lt_of_lt_of_le (mul_pos rp pos) (rq b).le) (child b)
    · have eq (b) : r*(q b*(v b/z b))=v b := by
        rw [←mul_assoc,rq]; by_cases no : z b=0
        · rw [no,dead (child b) no];ring
        · field_simp
      apply (div_le_iff₀ rp).mpr
      simpa only [mul_comm _ r,mul_add,mul_one,mul_sum,eq] using work
    · have eq (b) : r*(q b*(Real.log (q b/p a b)+k b/z b)) ≤ term (p a b) r (z b)+k b := by
        have norm := normalized rp ((hp a).1 b) (qp b)
        rw [rq] at norm
        rw [norm,mul_add,mul_add,←mul_assoc r (q b),rq]
        apply add_le_add_right
        rw [←mul_assoc,rq]
        by_cases no : z b=0
        · simpa [no] using (signs (child b)).2.2
        · exact le_of_eq (by field_simp)
      apply (le_div_iff₀ rp).mpr
      rw [mul_comm,mul_sum]
      exact (sum_le_sum (fun b _ => eq b)).trans entropy

theorem root_equivalence (G : Game) (hp : Nominal G) (w c : ℝ) :
    Robust G w c ↔ Flow G 1 w c := by
  constructor
  · intro h;simpa using scale G hp (r:=1) zero_le_one h
  · intro h;simpa using divide G hp zero_lt_one h

/-- The unfolded flow feasible triples form a convex cone, including zero reaches. -/
theorem combination (G : Game) {a b : ℝ} (ap : 0≤a) (bp : 0≤b)
    {r₁ w₁ c₁ r₂ w₂ c₂ : ℝ} (h₁ : Flow G r₁ w₁ c₁) (h₂ : Flow G r₂ w₂ c₂) :
    Flow G (a*r₁+b*r₂) (a*w₁+b*w₂) (a*c₁+b*c₂) := by
  induction G generalizing r₁ w₁ c₁ r₂ w₂ c₂ with
  | done =>
    exact ⟨add_nonneg (mul_nonneg ap h₁.1) (mul_nonneg bp h₂.1),by simp [h₁.2.1,h₂.2.1],
      add_nonneg (mul_nonneg ap h₁.2.2) (mul_nonneg bp h₂.2.2)⟩
  | node n p kids ih =>
    refine ⟨add_nonneg (mul_nonneg ap h₁.1) (mul_nonneg bp h₂.1),
      add_nonneg (mul_nonneg ap h₁.2.1) (mul_nonneg bp h₂.2.1),
      add_nonneg (mul_nonneg ap h₁.2.2.1) (mul_nonneg bp h₂.2.2.1),?_⟩
    intro i
    obtain ⟨x,v,k,xn,xc,xw,xe⟩ := h₁.2.2.2 i
    obtain ⟨y,u,l,yn,yc,yw,ye⟩ := h₂.2.2.2 i
    refine ⟨fun j => a*x j+b*y j,fun j => a*v j+b*u j,fun j => a*k j+b*l j,
      by rw [sum_add_distrib,←mul_sum,←mul_sum,xn,yn],fun j => ih i j (xc j) (yc j),?_,?_⟩
    · rw [sum_add_distrib,←mul_sum,←mul_sum]
      linarith [mul_le_mul_of_nonneg_left xw ap,mul_le_mul_of_nonneg_left yw bp]
    · have cmp (j : Bool) : term (p i j) (a*r₁+b*r₂) (a*x j+b*y j)+(a*k j+b*l j)
          ≤ a*(term (p i j) r₁ (x j)+k j)+b*(term (p i j) r₂ (y j)+l j) := by
        have xr : x j≤r₁ := xn ▸ single_le_sum (s:=univ) (fun u _ => (signs (xc u)).1) (mem_univ j)
        have yr : y j≤r₂ := yn ▸ single_le_sum (s:=univ) (fun u _ => (signs (yc u)).1) (mem_univ j)
        linarith [joint_convex (p:=p i j) ap bp h₁.1 h₂.1 (signs (xc j)).1 xr (signs (yc j)).1 yr]
      have h := sum_le_sum (s:=univ) (fun j _ => cmp j)
      apply h.trans
      rw [sum_add_distrib,←mul_sum,←mul_sum]
      exact add_le_add (mul_le_mul_of_nonneg_left xe ap) (mul_le_mul_of_nonneg_left ye bp)

#print axioms combination

#print axioms root_equivalence
end QueryDiscount.EntropyTree
