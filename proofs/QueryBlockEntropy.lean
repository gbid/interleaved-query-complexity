import QueryLocalCooling

namespace QueryDiscount.BlockEntropy
open Finset Adaptive
open scoped BigOperators
variable {X A : Type} [Fintype X]

theorem gibbs (p q f : X → ℝ) (pp : ∀x,0<p x) (qp : ∀x,0<q x) (qn : ∑x,q x=1)
    {Z : ℝ} (zp : 0<Z) (eq : ∑x,p x*Real.exp (f x)=Z) :
    (∑x,q x*f x) - (∑x,q x*Real.log (q x/p x)) ≤ Real.log Z := by
  let g (x : X) := f x-Real.log (q x/p x)-Real.log Z
  have term (x : X) : q x*Real.exp (g x)=p x*Real.exp (f x)/Z := by
    dsimp [g]
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log zp,Real.exp_log (div_pos (qp _) (pp _))]
    field_simp [(pp x).ne',(qp x).ne',zp.ne']
  have tangent := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g x)) (qp x).le)
  simp_rw [term,←sum_div,eq,div_self zp.ne',mul_add,mul_one,sum_add_distrib,qn] at tangent
  simp only [g,mul_sub,sum_sub_distrib,←sum_mul,qn,one_mul] at tangent
  linarith

theorem event (p q : X → ℝ) (pp : ∀x,0<p x) (qp : ∀x,0<q x)
    (pn : ∑x,p x=1) (qn : ∑x,q x=1) (E : Finset X) (ne : E.Nonempty) :
    (∑x∈E,q x)*(-Real.log (∑x∈E,p x))
      ≤ (∑x,q x*Real.log (q x/p x)) + Real.log 2 := by
  classical
  let a := ∑x∈E,p x
  have ap : 0<a := sum_pos (fun x _ => pp x) ne
  let f (x : X) := if x∈E then -Real.log a else 0
  let Z := ∑x,p x*Real.exp (f x)
  let _ : Nonempty X := ⟨ne.choose⟩
  have zp : 0<Z := sum_pos (fun x _ => mul_pos (pp x) (Real.exp_pos _)) univ_nonempty
  have h := gibbs p q f pp qp qn zp (show (∑x,p x*Real.exp (f x))=Z from rfl)
  have fsum : (∑x,q x*f x)=(∑x∈E,q x)*(-Real.log a) := by
    simp [f,mul_ite,←sum_mul]
  have major (x : X) : p x*Real.exp (f x) ≤ p x+(if x∈E then p x/a else 0) := by
    by_cases hx : x∈E
    · simp [f,hx,Real.exp_neg,Real.exp_log ap,div_eq_mul_inv,(pp x).le]
    · simp [f,hx]
  have bound := sum_le_sum (s:=univ) (fun x _ => major x)
  rw [sum_add_distrib,pn] at bound
  have tmp : (∑x,if x∈E then p x/a else 0)=1 := by simp [ ←sum_div,a,ap.ne']
  rw [tmp] at bound
  have zl : Z≤2 := by dsimp [Z];linarith
  rw [fsum] at h
  linarith [Real.log_le_log zp zl]

theorem expected_path (q f : A→X→ℝ) (qp : ∀a x,0<q a x) (qn : ∀a,∑ x,q a x=1)
    (K : ℝ) (bound : ∀a,∑x,q a x*f a x≤K) {n : ℕ} (T : Plan X A n) :
    (∑w,weight q T w*payoff f T w) ≤ K*n := by
  induction T with
  | stop => simp [payoff]
  | @step n a k ih =>
    change (∑w:X×Word X n,q a w.1*weight q (k w.1) w.2*(f a w.1+payoff f (k w.1) w.2)) ≤ _
    rw [Fintype.sum_prod_type]
    have row (x : X) : (∑v,q a x*weight q (k x) v*(f a x+payoff f (k x) v))
        = q a x*f a x + q a x*(∑v,weight q (k x) v*payoff f (k x) v) := by
      simp only [mul_add,mul_right_comm (q a x) _ (f a x),mul_assoc (q a x) _ (payoff f (k x) _),
        sum_add_distrib,←mul_sum,mass_total q qn,mul_one]
    simp_rw [row,sum_add_distrib]
    have cmp := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (ih x) (qp a x).le)
    rw [←sum_mul,qn,one_mul] at cmp
    push_cast;linarith [bound a]

theorem path_event (p q : A→X→ℝ) (pp : ∀a x,0<p a x) (qp : ∀a x,0<q a x)
    (pn : ∀a,∑ x,p a x=1) (qn : ∀a,∑ x,q a x=1) (K : ℝ)
    (bound : ∀a,(∑x,q a x*Real.log (q a x/p a x))≤K)
    {n : ℕ} (T : Plan X A n) (E : Finset (Word X n)) (ne : E.Nonempty) :
    (∑w∈E,weight q T w)*(-Real.log (∑w∈E,weight p T w)) ≤ K*n+Real.log 2 := by
  let l a x := Real.log (q a x/p a x)
  have like (w) : Real.log (weight q T w / weight p T w)=payoff l T w := by
    rw [LocalCooling.action_change p q pp qp T w,mul_div_cancel_left₀ _ (mass_pos p pp T w).ne',Real.log_exp]
  have h := event (weight p T) (weight q T) (mass_pos p pp T) (mass_pos q qp T)
    (mass_total p pn T) (mass_total q qn T) E ne
  simp_rw [like] at h
  exact h.trans (add_le_add_left (expected_path q l qp qn K bound T) _)

#print axioms path_event
end QueryDiscount.BlockEntropy
