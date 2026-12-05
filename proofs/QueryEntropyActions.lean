import QueryGridObstacles
import QueryEntropyFlow
import QueryEntropySeparation

namespace QueryDiscount.EntropyActions
open Finset Set Cert GridSupport GridGeometry GridRecursion GridCompact GridLines GridObstacles EntropyFlow
open scoped BigOperators
variable {X Q Z : Type} [Fintype Q] [Fintype Z]
abbrev Point := ℝ×ℝ

noncomputable def nom (M : Model X Q Z) (U : Finset X) (a : Action M U) (b : Bool) :=
  localMass M (child M U a.val b)/localMass M U

theorem nominal (M : Model X Q Z) (pos : ∀x,0<M.mass x) {U : Finset X} (a : Action M U) :
    (∀b,0<nom M U a b) ∧ (∑b,nom M U a b)=1 := by
  have P := positive_mass M pos a
  refine ⟨fun b => div_pos ?_ P,?_⟩
  · have tr := a.property true
    have fa := a.property false
    have count : (child M U a.val true).card+(child M U a.val false).card=U.card := by
      simpa only [child,Bool.eq_false_iff] using card_filter_add_card_filter_not (s:=U) (fun x => M.test a.val x=true)
    have nonempty : 0<(child M U a.val b).card := by cases b <;> omega
    obtain ⟨x,hx⟩ := card_pos.mp nonempty
    exact sum_pos' (fun y _ => M.nonneg y) ⟨x,hx,pos x⟩
  · simp only [Fintype.sum_bool,nom,←add_div,mass_partition,div_self P.ne']

def Forced (M : Model X Q Z) (S : Finset X→Set Point) (U : Finset X) (a : Action M U) : Set Point :=
  {z | ∃q : Bool→ℝ,(∀b,0≤q b) ∧ (∑b,q b)=1 ∧ ∃v : Bool→Point,
    (∀b,v b∈S (child M U a.val b)) ∧ z.1≤1+∑b,q b*(v b).1 ∧
    (∑b,q b*(Real.log (q b/nom M U a b)+(v b).2))≤z.2}

/-- A finite forced action attains its Gibbs support at every price where
the two child support values are attained. -/
theorem gibbs (M : Model X Q Z) (pos : ∀x,0<M.mass x) (S : Finset X→Set Point)
    {U : Finset X} (a : Action M U) (s : ℝ) (ψ : Bool→ℝ)
    (ach : ∀b,∃p∈S (child M U a.val b),p.1*s-p.2=ψ b) :
    ∃p∈Forced M S U a,s+moment M U a ψ = p.1*s-p.2 := by
  choose v hv eq using ach
  obtain ⟨pp,pn⟩ := nominal M pos a
  obtain ⟨q,qp,qn,dual,_⟩ := gibbs_attained (nom M U a) ψ pp pn
  let w := 1+∑b,q b*(v b).1
  let k := ∑b,q b*(Real.log (q b/nom M U a b)+(v b).2)
  refine ⟨(w,k),⟨q,fun b => (qp b).le,qn,v,hv,le_rfl,le_rfl⟩,?_⟩
  have meq : moment M U a ψ=Real.log (∑b,nom M U a b*Real.exp (ψ b)) := by
    unfold moment nom
    rw [Fintype.sum_bool,add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  rw [meq,←dual]
  dsimp only [w,k];simp only [Fintype.sum_bool,←eq];ring

/-- Works also for a tilted action which drops a positive nominal branch. -/
theorem entropy_nonneg (p q : Bool→ℝ) (pp : ∀b,0<p b) (pn : (∑b,p b)=1)
    (qp : ∀b,0≤q b) (qn : (∑b,q b)=1) : 0≤∑b,q b*Real.log (q b/p b) := by
  have row (b) : q b-p b≤q b*Real.log (q b/p b) := by
    by_cases zero : q b=0
    · simp [zero,(pp b).le]
    · have hq := lt_of_le_of_ne (qp b) (Ne.symm zero)
      have lo := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (pp b) hq)) hq.le
      rw [Real.log_div (pp b).ne' zero] at lo
      rw [Real.log_div zero (pp b).ne']
      have eq : q b*(p b/q b)=p b := by field_simp
      nlinarith
  have sums := sum_le_sum (s:=univ) (fun b _ => row b)
  simp only [sum_sub_distrib,pn,qn,sub_self] at sums;exact sums

theorem axes (M : Model X Q Z) (pos : ∀x,0<M.mass x) (S : Finset X→Set Point)
    {U : Finset X} (a : Action M U) (base : ∀b,(0,0)∈S (child M U a.val b)) {w c : ℝ} (wp : w≤0) (cp : 0≤c) :
    (w,c)∈Forced M S U a := by
  obtain ⟨pp,pn⟩ := nominal M pos a
  refine ⟨_,fun b => (pp b).le,pn,fun _ => (0,0),fun _ => base _,?_ ,?_⟩
  · simpa using wp.trans zero_le_one
  · simpa [fun b => (pp b).ne'] using cp

theorem cost (M : Model X Q Z) (pos : ∀x,0<M.mass x) (S : Finset X→Set Point)
    {U : Finset X} (a : Action M U) (cp : ∀b,∀p∈S (child M U a.val b),0≤p.2) {z : Point} (hz : z∈Forced M S U a) : 0≤z.2 := by
  obtain ⟨q,qp,qn,v,hv,_,hk⟩ := hz
  obtain ⟨pp,pn⟩ := nominal M pos a
  have kl := entropy_nonneg _ _ pp pn qp qn
  have nn := sum_nonneg (s:=univ) (fun b _ => mul_nonneg (qp b) (cp _ _ (hv b)))
  simp only [mul_add,sum_add_distrib] at hk
  linarith

#print axioms gibbs
#print axioms entropy_nonneg
end QueryDiscount.EntropyActions
