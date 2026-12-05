import QueryAdaptiveTilt
namespace QueryDiscount.PathVariance
open Adaptive Finset
open scoped BigOperators
variable {X A : Type} [Fintype X]

theorem nonnegative (q : A→X→ℝ) (qp : ∀a x,0≤q a x) {n : ℕ} (T : Plan X A n)
    (w : Word X n) : 0≤weight q T w := by
  induction T with
  | stop => exact zero_le_one
  | step a k ih => exact mul_nonneg (qp _ _) (ih _ _)

/-- Finite orthogonality identity and variance bound on any feedback plan.
Zero-probability branches are permitted. -/
theorem centered (q f : A→X→ℝ) (qp : ∀a x,0≤q a x) (qn : ∀a,∑x,q a x=1)
    (zero : ∀a,∑x,q a x*f a x=0) (V : ℝ) (var : ∀a,∑x,q a x*(f a x)^2≤V)
    {n : ℕ} (T : Plan X A n) :
    (∑w,weight q T w*payoff f T w)=0 ∧ (∑w,weight q T w*(payoff f T w)^2)≤n*V := by
  induction T with
  | stop => simp [payoff]
  | @step n a k ih =>
    have line (x : X) : (∑w, q a x * weight q (k x) w * (f a x + payoff f (k x) w))=q a x*f a x := by
      simp only [mul_add,mul_right_comm (q a x) _ (f a x),mul_assoc (q a x) _ (payoff f (k x) _),
        sum_add_distrib,←mul_sum,mass_total q qn,(ih x).1,mul_one,mul_zero,add_zero]
    have square (x : X) : (∑w,q a x*weight q (k x) w*(f a x+payoff f (k x) w)^2)
        = q a x*((f a x)^2+(∑w,weight q (k x) w*(payoff f (k x) w)^2)) := by
      simp_rw [show ∀w, q a x*weight q (k x) w*(f a x+payoff f (k x) w)^2=
          (q a x*(f a x)^2)*weight q (k x) w+(2*q a x*f a x)*(weight q (k x) w*payoff f (k x) w)+
            q a x*(weight q (k x) w*(payoff f (k x) w)^2) from fun _ => by ring,
        sum_add_distrib,←mul_sum,mass_total q qn,(ih x).1,mul_one,mul_zero,add_zero,mul_add]
    constructor
    · change (∑w:X×Word X n,q a w.1*weight q (k w.1) w.2*(f a w.1+payoff f (k w.1) w.2))=0
      rw [Fintype.sum_prod_type];simp_rw [line];exact zero a
    · change (∑w:X×Word X n,q a w.1*weight q (k w.1) w.2*(f a w.1+payoff f (k w.1) w.2)^2)≤(n+1:ℕ)*V
      rw [Fintype.sum_prod_type];simp_rw [square]
      have h := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (add_le_add_right (ih x).2 ((f a x)^2)) (qp a x))
      apply h.trans
      simp_rw [mul_add,sum_add_distrib,←sum_mul,qn,one_mul]
      push_cast;linarith [var a]

theorem chebyshev (q f : A→X→ℝ) (qp : ∀a x,0≤q a x) (qn : ∀a,∑x,q a x=1)
    (zero : ∀a,∑x,q a x*f a x=0) (V : ℝ) (var : ∀a,∑x,q a x*(f a x)^2≤V)
    {n : ℕ} (T : Plan X A n) {r : ℝ} (rp : 0<r) :
    (∑w,if r≤|payoff f T w| then weight q T w else 0)≤n*V/r^2 := by
  classical
  apply (le_div_iff₀ (sq_pos_of_pos rp)).mpr
  rw [sum_mul]
  apply le_trans _ (centered q f qp qn zero V var T).2
  apply sum_le_sum;intro w _
  have nn := nonnegative q qp T w
  split
  · rename_i h
    exact mul_le_mul_of_nonneg_left (by nlinarith [sq_abs (payoff f T w),mul_self_le_mul_self rp.le h]) nn
  · simp [mul_nonneg nn (sq_nonneg _)]

#print axioms centered
#print axioms chebyshev
end QueryDiscount.PathVariance
