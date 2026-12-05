import QueryBlockEntropy
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

namespace QueryDiscount.EntropyFlow
open Finset
open scoped BigOperators

/-- Reach-scaled contribution from one outgoing outcome with nominal probability p. -/
noncomputable def term (p r x : ℝ) := r*((x/r)*Real.log (x/r))-x*Real.log p

theorem normalized {p r q : ℝ} (rp : 0<r) (pp : 0<p) (_qp : 0≤q) :
    term p r (r*q) = r*(q*Real.log (q/p)) := by
  by_cases z : q=0
  · simp [z,term]
  · have eq : r*q/r=q := mul_div_cancel_left₀ _ rp.ne'
    rw [term,eq,Real.log_div z pp.ne'];ring

theorem joint_convex {a b p r s x y : ℝ} (ap : 0≤a) (bp : 0≤b) (rp : 0≤r) (sp : 0≤s)
    (xp : 0≤x) (xr : x≤r) (yp : 0≤y) (ys : y≤s) :
    term p (a*r+b*s) (a*x+b*y) ≤ a*term p r x+b*term p s y := by
  let R := a*r+b*s
  have nn : 0≤R := add_nonneg (mul_nonneg ap rp) (mul_nonneg bp sp)
  have ex : r*(x/r)=x := by
    by_cases z : r=0
    · have h : x=0 := by linarith
      simp [z,h]
    · field_simp
  have ey : s*(y/s)=y := by
    by_cases z : s=0
    · have h : y=0 := by linarith
      simp [z,h]
    · field_simp
  by_cases rz : R=0
  · have ar : a*r=0 := by dsimp [R] at rz;linarith [mul_nonneg ap rp,mul_nonneg bp sp]
    have bs : b*s=0 := by dsimp [R] at rz;linarith [mul_nonneg ap rp,mul_nonneg bp sp]
    have ax : a*x=0 := le_antisymm (ar ▸ mul_le_mul_of_nonneg_left xr ap) (mul_nonneg ap xp)
    have byy : b*y=0 := le_antisymm (bs ▸ mul_le_mul_of_nonneg_left ys bp) (mul_nonneg bp yp)
    unfold term
    simp only [ar,bs,ax,byy,zero_add,zero_mul,sub_zero,mul_sub,←mul_assoc]
    simp
  · have Rpos : 0<R := lt_of_le_of_ne nn (Ne.symm rz)
    let A := a*r/R
    let B := b*s/R
    have An : 0≤A := div_nonneg (mul_nonneg ap rp) nn
    have Bn : 0≤B := div_nonneg (mul_nonneg bp sp) nn
    have sum : A+B=1 := by dsimp [A,B];rw [←add_div];exact div_self rz
    have Z : A*(x/r)+B*(y/s)=(a*x+b*y)/R := by
      dsimp [A,B]
      rw [show a*r/R*(x/r)=(a*(r*(x/r)))/R by ring, show b*s/R*(y/s)=(b*(s*(y/s)))/R by ring,ex,ey,add_div]
    have h := Real.convexOn_mul_log.2
      (show x/r∈Set.Ici (0:ℝ) from div_nonneg xp rp) (show y/s∈Set.Ici (0:ℝ) from div_nonneg yp sp) An Bn sum
    simp only [smul_eq_mul] at h
    rw [Z] at h
    have big := mul_le_mul_of_nonneg_left h Rpos.le
    have aa : R*A=a*r := by dsimp [A];field_simp
    have bb : R*B=b*s := by dsimp [B];field_simp
    rw [mul_add,←mul_assoc R A,aa,←mul_assoc R B,bb] at big
    change R*((a*x+b*y)/R*Real.log ((a*x+b*y)/R))-(a*x+b*y)*Real.log p ≤ _
    unfold term
    linarith

variable {X : Type} [Fintype X]

/-- At one forced action Gibbs duality is exact, with an explicit positive maximizer. -/
theorem gibbs_attained (p v : X→ℝ) (pp : ∀x,0<p x) (total : ∑x,p x=1) :
    let Z := ∑x,p x*Real.exp (v x)
    ∃q:X→ℝ,(∀x,0<q x) ∧ (∑x,q x=1) ∧
      (∑x,q x*v x)-(∑x,q x*Real.log (q x/p x))=Real.log Z ∧
      ∀y:X→ℝ,(∀x,0<y x) → (∑x,y x=1) →
        (∑x,y x*v x)-(∑x,y x*Real.log (y x/p x))≤Real.log Z := by
  classical
  intro Z
  have ne : Nonempty X := by
    by_contra! h
    let _ : IsEmpty X := h
    simp at total
  have zp : 0<Z := sum_pos (fun x _ => mul_pos (pp x) (Real.exp_pos _)) univ_nonempty
  let q (x : X) := p x*Real.exp (v x)/Z
  have qp (x) : 0<q x := div_pos (mul_pos (pp _) (Real.exp_pos _)) zp
  have norm : ∑x,q x=1 := by dsimp [q];rw [←sum_div];exact div_self zp.ne'
  have like (x) : Real.log (q x/p x)=v x-Real.log Z := by
    rw [show q x/p x=Real.exp (v x)/Z by dsimp [q];field_simp [(pp x).ne'],Real.log_div (Real.exp_ne_zero _) zp.ne',Real.log_exp]
  refine ⟨q,qp,norm,?_,fun y yp yn => BlockEntropy.gibbs p y v pp yp yn zp rfl⟩
  simp only [like,mul_sub,sum_sub_distrib,←sum_mul,norm,one_mul];ring

#print axioms joint_convex
#print axioms gibbs_attained
end QueryDiscount.EntropyFlow
