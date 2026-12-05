import QueryMarginalKernel
namespace QueryDiscount.MarginalKernel
open Finset
open scoped BigOperators
noncomputable section
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def budget (I : Type) [Fintype I] [DecidableEq I] (k : ℕ) (C : ℝ) := ∑J∈small (I:=I) k,C^J.card
def average (Q : (I→X)→ℝ) (p : X→ℝ) (k : ℕ) (x : I→X) := ∑y,Q y*kernel p k x y
def repair (Q : (I→X)→ℝ) (p : X→ℝ) (k : ℕ) (C : ℝ) (x : I→X) :=
  Q x/budget I k C+mass p x*(1-average Q p k x/budget I k C)
theorem kernel_bound (p : X→ℝ) (pp : ∀x,0<p x) {C : ℝ} (one : 1≤C) (cp : ∀x,1≤C*p x)
    (k : ℕ) (x y : I→X) : kernel p k x y≤budget I k C := by
  apply sum_le_sum;intro J _
  have rowBound (i : I) : |center p (x i) (y i)|≤C := by
    by_cases h : x i=y i
    · have h' := (div_le_iff₀ (pp (y i))).mpr (cp _)
      simp only [center,hit,if_pos h,abs_le]
      exact ⟨by linarith [one_div_pos.mpr (pp (y i))],by linarith⟩
    · simp [center,hit,h,one]
  calc
    _ ≤ |feature p J x y| := le_abs_self _
    _ = ∏i∈J,|center p (x i) (y i)| := by simp [feature,abs_prod]
    _ ≤ ∏_i∈J,C := prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => rowBound i)
    _ = _ := by simp

theorem budget_pos {C : ℝ} (c : 0≤C) (k : ℕ) : 0<budget I k C := by
  have em : (∅:Finset I)∈small k := by simp [small]
  have h := single_le_sum (fun (J : Finset I) (_ : J∈small k) => pow_nonneg c J.card) em
  dsimp [budget];simpa using (lt_of_lt_of_le (by simp : (0:ℝ)<C^(∅:Finset I).card) h)

theorem cylinder_prod (p : X→ℝ) (pn : ∑x,p x=1) (pp : ∀x,0<p x) (S : Finset I) (w : I→X) :
    (∑x,mass p x*cylinder S w x)=marginal p S w := by
  simpa [feature] using term p pn pp S ∅ w w

/-- A law with exactly prescribed low-order product marginals dominates any
given law pointwise, at an explicit finite price. -/
theorem repair_law [Nonempty X] (p : X→ℝ) (pn : ∑x,p x=1) (pp : ∀x,0<p x)
    (Q : (I→X)→ℝ) (qn : ∑x,Q x=1) (qp : ∀x,0≤Q x)
    (k : ℕ) {C : ℝ} (one : 1≤C) (cp : ∀x,1≤C*p x) :
    (∀x,Q x/budget I k C≤repair Q p k C x) ∧ (∀x,0≤repair Q p k C x) ∧
    (∀S : Finset I,S.card≤k → ∀w : I→X,
      (∑x,repair Q p k C x*cylinder S w x)=marginal p S w) ∧
    (∑x,repair Q p k C x)=1 := by
  let B:=budget I k C
  have bp : 0<B := budget_pos (zero_le_one.trans one) _
  have low (x : I→X) : Q x/B≤repair Q p k C x := by
    have row : average Q p k x≤B := by
      calc
        _ ≤ ∑y,Q y*B := sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (kernel_bound p pp one cp _ _ _) (qp y)
        _ = _ := by rw [←sum_mul,qn,one_mul]
    exact le_add_of_nonneg_right (mul_nonneg (prod_nonneg fun i _ => (pp _).le) (sub_nonneg.mpr ((div_le_one bp).mpr row)))
  have cylinderEq (S : Finset I) (sk : S.card≤k) (w : I→X) :
      (∑x,repair Q p k C x*cylinder S w x)=marginal p S w := by
    have rep (y : I→X) := reproduce p pn pp k S sk w y
    have projection : (∑x,mass p x*cylinder S w x*average Q p k x)=∑y,Q y*cylinder S w y := by
      unfold average
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl;intro y _
      rw [←rep, mul_sum];apply sum_congr rfl;intro x _;ring
    have decomp (x : I→X) : repair Q p k C x*cylinder S w x=
        (Q x*cylinder S w x)/B+mass p x*cylinder S w x-
          (mass p x*cylinder S w x*average Q p k x)/B := by unfold repair;dsimp [B];ring
    simp_rw [decomp];rw [sum_sub_distrib,sum_add_distrib,←sum_div,←sum_div,projection,cylinder_prod p pn pp];ring
  refine ⟨low,fun x => (div_nonneg (qp x) bp.le).trans (low x),cylinderEq,?_⟩
  let w : I→X := fun _ => Classical.choice ‹Nonempty X›
  simpa [cylinder,marginal] using cylinderEq ∅ (by simp) w
#print axioms repair_law
end
end QueryDiscount.MarginalKernel
