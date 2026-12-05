import QueryAdaptiveTilt
import Mathlib.Topology.Order.IntermediateValue

namespace QueryDiscount.LocalCooling
open Set Finset
open scoped BigOperators

/-- Two local potentials after a scheduler forces its first action. -/
theorem select_temperature (K L v w : ℝ → ℝ) {s : ℝ}
    (hs : 0 ≤ s) (h0 : L 0 = 0)
    (wcont : ContinuousOn w (Icc 0 s))
    (endSlope : v s ≤ w s) (state : ∀u ∈ Icc 0 s, K u ≤ L u)
    (tangent : ∀u ∈ Icc 0 s, K s + (u-s)*v s ≤ K u) (k0 : K 0 = 0) :
    ∃u ∈ Icc 0 s, v s ≤ w u ∧ u*w u-L u ≤ s*v s-K s := by
  by_cases h : v s ≤ w 0
  · have H := tangent 0 ⟨le_rfl,hs⟩
    exact ⟨0,⟨le_rfl,hs⟩,h,by rw [h0,k0] at *;nlinarith⟩
  · obtain ⟨u,hu,eq⟩ := intermediate_value_Icc hs wcont
        (show v s ∈ Icc (w 0) (w s) from ⟨(lt_of_not_ge h).le,endSlope⟩)
    exact ⟨u,hu,eq.ge,by rw [eq];linarith [tangent u hu,state u hu]⟩

/-- Log-likelihood of exponential tilting equals the one-step entropy potential
after adding the expected remaining entropy of the selected child. -/
theorem entropy_transfer {X : Type} [Fintype X] (q m k h : X → ℝ)
    (s Z L W : ℝ) (norm : ∑x,q x=1)
    (like : ∀x,m x=k x-Real.log Z)
    (partition : L=s+Real.log Z) (grad : W=1+∑x,q x*h x) :
    (∑x,q x*(m x+(s*h x-k x))) = s*W-L := by
  simp_rw [like,show ∀ x,k x-Real.log Z+(s*h x-k x)=s*h x-Real.log Z from fun _ => by ring]
  simp_rw [mul_sub,mul_left_comm (q _) s]
  rw [sum_sub_distrib,←mul_sum,←sum_mul,norm,grad,partition]
  ring

open Adaptive

theorem action_change {X A : Type} (p q : A→X→ℝ)
    (pp : ∀a x,0<p a x) (qp : ∀a x,0<q a x)
    {n : ℕ} (T : Plan X A n) (w : Word X n) :
    weight q T w=weight p T w*Real.exp (payoff (fun a x => Real.log (q a x/p a x)) T w) := by
  induction T with
  | stop => simp [weight,payoff]
  | step a k ih =>
    simp only [weight,payoff,Real.exp_add,Real.exp_log (div_pos (qp _ _) (pp _ _))]
    rw [ih w.1 w.2];field_simp [(pp a w.1).ne']

/-- The nonasymptotic adaptive change of measure permits two telescoping
potentials. The work payoff and compensated likelihood need not be raw probes. -/
theorem adaptive_converse {X A : Type} [Fintype X] [Fintype A] [Nonempty A]
    (p q work entropy : A→X→ℝ)
    (pp : ∀a x,0<p a x) (qp : ∀a x,0<q a x) (norm : ∀a,∑ x,q a x=1)
    (b K : ℝ) (hc : ∀a,b<∑ x,q a x*work a x)
    (he : ∀a,(∑ x,q a x*entropy a x)<K) :
    ∃ρ σ : ℝ,0≤ρ ∧ ρ<1 ∧ 0≤σ ∧ σ<1 ∧ ∀n (T : Plan X A n) (E : Word X n→Prop)
      [DecidablePred E] (L : ℝ)
      (cost : ∀w,b*n<payoff work T w → E w)
      (ent : ∀w,payoff entropy T w<K*n →
        payoff (fun a x => Real.log (q a x/p a x)) T w≤L),
      (1-ρ^n-σ^n)*Real.exp (-L) ≤ ∑w,if E w then weight p T w else 0 := by
  classical
  obtain ⟨ρ,rp,rs,lo⟩ := adaptive_tail q (fun a x => -work a x) qp norm (-b)
    (fun a => by simpa [sum_neg_distrib] using neg_lt_neg (hc a))
  obtain ⟨σ,sp,ss,hi⟩ := adaptive_tail q entropy qp norm K he
  refine ⟨ρ,σ,rp,rs,sp,ss,?_⟩
  intro n T E dec L cost ent
  let good w := if E w then weight p T w else 0
  have one (w) : weight q T w ≤ (if -b*n≤payoff (fun a x => -work a x) T w then weight q T w else 0)+
      (if K*n≤payoff entropy T w then weight q T w else 0)+Real.exp L*good w := by
    have vn := (mass_pos q qp T w).le
    have mn := (mass_pos p pp T w).le
    have gp : 0≤good w := by unfold good;split <;> first | exact mn | exact le_rfl
    have ep := mul_nonneg (Real.exp_nonneg L) gp
    rw [negative_path]
    by_cases small : b*n<payoff work T w
    · simp only [neg_mul,neg_le_neg_iff,not_le.mpr small,ite_false,zero_add];split
      · linarith
      · rename_i light
        rw [action_change p q pp qp,show good w=weight p T w from if_pos (cost w small),
            mul_comm (Real.exp _)]
        simpa only [zero_add] using (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ent w (lt_of_not_ge light))) mn)
    · simp only [neg_mul,neg_le_neg_iff,le_of_not_gt small,ite_true];split <;> linarith
  have agg := sum_le_sum (s:=univ) (fun w _ => one w)
  rw [mass_total q norm T,sum_add_distrib,sum_add_distrib,←mul_sum] at agg
  have lb : 1-ρ^n-σ^n ≤ Real.exp L*∑ w,good w := by linarith [lo n T,hi n T]
  calc
    _ ≤ (Real.exp L*∑ w,good w)*Real.exp (-L) :=
      mul_le_mul_of_nonneg_right lb (Real.exp_nonneg _)
    _ = _ := by rw [mul_right_comm,←Real.exp_add,add_neg_cancel,Real.exp_zero,one_mul]

#print axioms select_temperature
#print axioms entropy_transfer
#print axioms adaptive_converse
end QueryDiscount.LocalCooling
