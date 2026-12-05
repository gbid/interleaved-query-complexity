import QueryEntropyActions

namespace QueryDiscount.EntropyConvexAction
open Finset Set EntropyActions EntropyFlow GridRecursion
open scoped BigOperators
variable {X Q Z : Type} [Fintype Q] [Fintype Z]

theorem convex (M : Model X Q Z) (pos : ∀x,0<M.mass x) {U : Finset X} (a : Action M U)
    (S : Finset X→Set Point) (cv : ∀b,Convex ℝ (S (child M U a.val b))) :
    Convex ℝ (Forced M S U a) := by
  rintro x ⟨q,qp,qn,v,hv,xw,xc⟩ y ⟨r,rp,rn,u,hu,yw,yc⟩ α β ap bp ab
  let z (b : Bool) := α*q b+β*r b
  have zp (b) : 0≤z b := add_nonneg (mul_nonneg ap (qp b)) (mul_nonneg bp (rp b))
  have zn : (∑b,z b)=1 := by simp only [z,sum_add_distrib,←mul_sum,qn,rn,mul_one,ab]
  let g (b : Bool) : Point := if z b=0 then v b else ((α*q b)/z b) • v b+((β*r b)/z b) • u b
  have pair (b : Bool) : g b∈S (child M U a.val b) ∧ z b • g b = (α*q b) • v b+(β*r b) • u b := by
    by_cases zero : z b=0
    · have hq : α*q b=0 := by dsimp [z] at zero;linarith [mul_nonneg ap (qp b),mul_nonneg bp (rp b)]
      have hr : β*r b=0 := by dsimp [z] at zero;linarith
      simp [g,zero,hq,hr,hv b]
    · have e : α*q b/z b+β*r b/z b=1 := by rw [←add_div];exact div_self zero
      have inside := cv b (hv b) (hu b) (div_nonneg (mul_nonneg ap (qp b)) (zp b)) (div_nonneg (mul_nonneg bp (rp b)) (zp b)) e
      refine ⟨by simpa only [g,if_neg zero] using inside,?_⟩
      simp only [g,if_neg zero,smul_add,smul_smul]
      congr 2 <;> field_simp
  have axis (b : Bool) : z b*(g b).1=α*(q b*(v b).1)+β*(r b*(u b).1) ∧
      z b*(g b).2=α*(q b*(v b).2)+β*(r b*(u b).2) := by
    have fst := congrArg Prod.fst (pair b).2
    have snd := congrArg Prod.snd (pair b).2
    change z b*(g b).1=α*q b*(v b).1+β*r b*(u b).1 at fst
    change z b*(g b).2=α*q b*(v b).2+β*r b*(u b).2 at snd
    constructor <;> linarith
  refine ⟨z,zp,zn,g,fun b => (pair b).1,?_,?_⟩
  · change α*x.1+β*y.1≤1+∑b,z b*(g b).1
    simp_rw [(axis _).1,sum_add_distrib,←mul_sum]
    nlinarith [mul_le_mul_of_nonneg_left xw ap,mul_le_mul_of_nonneg_left yw bp]
  · have pp := (nominal M pos a).1
    have kl (b : Bool) : z b*Real.log (z b/nom M U a b) ≤ α*(q b*Real.log (q b/nom M U a b))+β*(r b*Real.log (r b/nom M U a b)) := by
      have qr : q b≤1 := (single_le_sum (s:=univ) (fun i _ => qp i) (mem_univ b)).trans_eq qn
      have rr : r b≤1 := (single_le_sum (s:=univ) (fun i _ => rp i) (mem_univ b)).trans_eq rn
      have j := joint_convex (p:=nom M U a b) ap bp zero_le_one zero_le_one (qp b) qr (rp b) rr
      have eq {e : ℝ} (en : 0≤e) : term (nom M U a b) 1 e=e*Real.log (e/nom M U a b) := by
        simpa using normalized (r:=1) zero_lt_one (pp b) en
      simpa only [mul_one,ab,eq (qp b),eq (rp b),←show z b=α*q b+β*r b from rfl,eq (zp b)] using j
    have row (b : Bool) : z b*(Real.log (z b/nom M U a b)+(g b).2)≤
      α*(q b*(Real.log (q b/nom M U a b)+(v b).2))+β*(r b*(Real.log (r b/nom M U a b)+(u b).2)) := by
      linarith [kl b,(axis b).2]
    have sums := sum_le_sum (s:=univ) (fun b _ => row b)
    apply sums.trans
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left xc ap) (mul_le_mul_of_nonneg_left yc bp)

#print axioms convex
end QueryDiscount.EntropyConvexAction
