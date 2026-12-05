import QueryPathVariance

namespace QueryDiscount.WidthSteering
open Finset Adaptive PathVariance
open scoped BigOperators
variable {X A : Type} [Fintype X]

/-- Linear tilting steers a centered increment to mean b and pays
exactly b²/v in one-step chi-square divergence. -/
theorem localTilt (p y : X → ℝ) (pn : ∑x,p x=1) (zero : ∑x,p x*y x=0)
    {v : ℝ} (vp : 0<v) (var : ∑x,p x*(y x)^2=v) (b : ℝ) :
    (∑x,p x*(1+b/v*y x))=1 ∧ (∑x,p x*(1+b/v*y x)*y x)=b ∧
    (∑x,p x*(1+b/v*y x)^2)=1+b^2/v := by
  have one (x : X) : p x*(1+b/v*y x)=p x+(b/v)*(p x*y x) := by ring
  have two (x : X) : p x*(1+b/v*y x)*y x=p x*y x+(b/v)*(p x*y x^2) := by ring
  have three (x : X) : p x*(1+b/v*y x)^2=p x+(2*b/v)*(p x*y x)+(b/v)^2*(p x*y x^2) := by ring
  constructor
  · simp only [one,sum_add_distrib,←mul_sum,pn,zero,mul_zero,add_zero]
  constructor
  · simp only [two,sum_add_distrib,←mul_sum,zero,var,zero_add];field_simp
  · simp only [three,sum_add_distrib,←mul_sum,pn,zero,var,mul_zero,add_zero];field_simp

omit [Fintype X] in
private theorem productWeight (p r : A → X → ℝ) {n : ℕ} (T : Plan X A n) (w : Word X n) :
    weight (fun a x => p a x*r a x) T w=weight p T w*weight r T w := by
  induction T with
  | stop => simp [weight]
  | step a k ih => simp only [weight,ih];ring

omit [Fintype X] in
private theorem squareWeight (r : A → X → ℝ) {n : ℕ} (T : Plan X A n) (w : Word X n) :
    weight (fun a x => (r a x)^2) T w=(weight r T w)^2 := by
  induction T with
  | stop => simp [weight]
  | step a k ih => simp only [weight,ih,mul_pow]

private theorem weightBound (q : A → X → ℝ) (qp : ∀a x,0≤q a x) {C : ℝ} (cp : 0≤C)
    (bound : ∀a,∑x,q a x≤C) {n : ℕ} (T : Plan X A n) : ∑w,weight q T w≤C^n := by
  induction T with
  | stop => change (∑_ : Unit,(1:ℝ))≤C^0;simp
  | @step n a k ih =>
    change (∑w : X×Word X n,q a w.1*weight q (k w.1) w.2)≤_
    rw [Fintype.sum_prod_type,pow_succ']
    simp_rw [←mul_sum]
    calc
      _ ≤ ∑x,q a x*C^n := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ih x) (qp a x))
      _ ≤ _ := by rw [←sum_mul];exact mul_le_mul_of_nonneg_right (bound a) (pow_nonneg cp _)

/-- Transfers a steered finite path event back to its physical mass, uniformly
over the feedback tree, by controlling the product likelihood's second moment. -/
theorem transfer (p r : A → X → ℝ) (pp : ∀a x,0≤p a x) {C : ℝ} (cp : 0≤C)
    (cost : ∀a,∑x,p a x*(r a x)^2≤C) {n : ℕ} (T : Plan X A n) (E : Finset (Word X n)) :
    (∑w ∈ E,weight (fun a x => p a x*r a x) T w)^2≤(∑w ∈ E,weight p T w)*C^n := by
  let q := fun a x => p a x*(r a x)^2
  have qp a x : 0≤q a x := mul_nonneg (pp a x) (sq_nonneg _)
  have nn (w : Word X n) := nonnegative p pp T w
  have qn (w : Word X n) := nonnegative q qp T w
  have pt (w : Word X n) : (weight (fun a x => p a x*r a x) T w)^2=weight p T w*weight q T w := by
    simp only [q,productWeight,squareWeight];ring
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul E (fun w _ => nn w) (fun w _ => qn w) (fun w _ => (pt w).le)
  exact h.trans (mul_le_mul_of_nonneg_left ((sum_le_univ_sum_of_nonneg (s:=E) (fun w => qn w)).trans
    (weightBound q qp cp cost T)) (sum_nonneg (fun w _ => nn w)))

/-- A uniformly nondegenerate, bounded feedback walk has positive physical
mass in a target window around a prescribed small per-step drift. -/
theorem hit (p y : A → X → ℝ) (pp : ∀a x,0≤p a x) (pn : ∀a,∑x,p a x=1)
    (zero : ∀a,∑x,p a x*y a x=0) (v : A→ℝ) (var : ∀a,∑x,p a x*(y a x)^2=v a)
    {L B b : ℝ} (lp : 0<L) (ell : ∀a,L≤v a) (bounded : ∀a x,|y a x|≤B)
    (small : |b| *B≤L) {n : ℕ} (T : Plan X A n) {radius : ℝ} (rp : 0<radius)
    (wide : n*(B+|b|)^2/radius^2≤1/2) :
    (1/2:ℝ)^2 ≤ (∑w,if |payoff (fun a x => y a x-b) T w|<radius then weight p T w else 0)*
      (1+b^2/L)^n := by
  classical
  let r := fun a x => 1+b/v a*y a x
  let q := fun a x => p a x*r a x
  let f := fun a x => y a x-b
  have vp a : 0<v a := lp.trans_le (ell a)
  have moments a := localTilt (p a) (y a) (pn a) (zero a) (vp a) (var a) b
  have qp a x : 0≤q a x := by
    have mag : |b*(y a x)|≤v a := by rw [abs_mul];exact (mul_le_mul_of_nonneg_left (bounded a x) (abs_nonneg _)).trans (small.trans (ell a))
    have low := (abs_le.mp mag).1
    have pos : 0≤1+b/v a*y a x := by rw [div_mul_eq_mul_div];have h : -1≤b*y a x/v a := (le_div_iff₀ (vp a)).mpr (by linarith);linarith
    exact mul_nonneg (pp a x) pos
  have qn a : ∑x,q a x=1 := (moments a).1
  have mean a : ∑x,q a x*f a x=0 := by
    change (∑x,q a x*(y a x-b))=0
    simp only [mul_sub,sum_sub_distrib,←sum_mul,qn,one_mul]
    exact sub_eq_zero.mpr (moments a).2.1
  have varq a : ∑x,q a x*(f a x)^2≤(B+|b|)^2 := by
    rw [←one_mul ((B+|b|)^2),←qn a,sum_mul]
    apply sum_le_sum;intro x _
    apply mul_le_mul_of_nonneg_left _ (qp a x)
    have bound : |f a x|≤B+|b| := (abs_sub _ _).trans (add_le_add (bounded a x) (le_refl |b|))
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (f a x)) bound 2
  have miss := (chebyshev q f qp qn mean _ varq T rp).trans wide
  let E := univ.filter (fun w : Word X n => |payoff f T w|<radius)
  have add : (∑w ∈ E,weight q T w)+(∑w,if radius≤|payoff f T w| then weight q T w else 0)=1 := by
    rw [show (∑w ∈ E,weight q T w)=∑w,if |payoff f T w|<radius then weight q T w else 0 by simp [E,sum_filter]]
    rw [←sum_add_distrib,←mass_total q qn T]
    apply sum_congr rfl;intro w _
    by_cases h : |payoff f T w|<radius <;> simp [h,not_lt.mp,not_le.mpr]
  have half : (1/2:ℝ)≤∑w ∈ E,weight q T w := by linarith
  have localCost a : ∑x,p a x*(r a x)^2 ≤ 1+b^2/L := by
    change (∑x,p a x*(1+b/v a*y a x)^2)≤_
    rw [(moments a).2.2]
    exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) lp (ell a)) _
  have bound := transfer p r pp (by positivity : 0≤1+b^2/L) localCost T E
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1/2) half 2
  simpa only [E,sum_filter,f] using sq.trans bound

#print axioms hit
#print axioms localTilt
#print axioms transfer
end QueryDiscount.WidthSteering
