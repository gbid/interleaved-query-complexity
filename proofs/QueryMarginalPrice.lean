import QueryMarginalDomination
namespace QueryDiscount.MarginalKernel
open Finset
open scoped BigOperators
noncomputable section

theorem budget_price {I : Type} [Fintype I] [DecidableEq I] (k : ℕ) {u C : ℝ}
    (un : 0≤u) (us : u≤1) (cn : 0≤C) :
    u^k*budget I k C≤(1+u*C)^(Fintype.card I) := by
  unfold budget;rw [mul_sum]
  calc
    _ ≤ ∑J∈small (I:=I) k,(u*C)^J.card := by
      apply sum_le_sum;intro J hj;rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one un us (mem_filter.mp hj).2) (pow_nonneg cn _)
    _ ≤ ∑J∈(univ:Finset I).powerset,(u*C)^J.card :=
      sum_le_sum_of_subset_of_nonneg (fun _ _ => mem_powerset.mpr (subset_univ _))
        (fun J _ _ => pow_nonneg (mul_nonneg un cn) J.card)
    _ = _ := by
      have prod := prod_add_one (s:=(univ:Finset I)) (f:=fun _ => u*C)
      rw [add_comm 1 (u*C)];simpa only [prod_const,card_univ] using prod.symm

theorem log_budget (n k : ℕ) {a C : ℝ} (an : 0≤a) (cn : 0≤C) :
    Real.log (budget (Fin n) k C)≤a*k+C*Real.exp (-a)*n := by
  let u := Real.exp (-a)
  have un : 0<u := Real.exp_pos _
  have us : u≤1 := Real.exp_le_one_iff.mpr (by linarith)
  have ub := budget_price (I:=Fin n) k un.le us cn
  rw [Fintype.card_fin] at ub
  have one : 0<1+u*C := by positivity
  have low := Real.log_le_log (mul_pos (pow_pos un _) (budget_pos cn _)) ub
  rw [Real.log_mul (pow_pos un _).ne' (budget_pos cn _).ne',Real.log_pow,Real.log_pow] at low
  have logu : Real.log u= -a := Real.log_exp _
  rw [logu] at low
  have near := Real.log_le_sub_one_of_pos one
  nlinarith [mul_le_mul_of_nonneg_left near (Nat.cast_nonneg n)]
theorem linear_price (n k : ℕ) {C : ℝ} (cn : 0≤C) (cl : C≤8) (ck : (k:ℝ)≤n/1000000) :
    Real.log (budget (Fin n) k C)≤(28/1000000:ℝ)*n := by
  have ub := log_budget n k (a:=20) (by norm_num) cn
  have exp20 : (1048576:ℝ)≤Real.exp 20 := by
    have e : (2:ℝ)≤Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have t:= pow_le_pow_left₀ (by norm_num : (0:ℝ)≤2) e 20
    rw [←Real.exp_nat_mul] at t;norm_num at t ⊢;exact t
  have sm : Real.exp (-20:ℝ)≤1/1048576 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<1048576)]
    linarith
  have bd := mul_le_mul_of_nonneg_right (mul_le_mul cl sm (Real.exp_nonneg _) (by norm_num)) (Nat.cast_nonneg n)
  linarith
#print axioms log_budget
#print axioms linear_price
end
end QueryDiscount.MarginalKernel
