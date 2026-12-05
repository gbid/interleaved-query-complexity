import QueryMarginalSeparation
namespace QueryDiscount.MarginalKernel
open Finset Filter
open scoped BigOperators Topology
noncomputable section

theorem sublinear_price {C : ℝ} (one : 1≤C) (k : ℕ→ℕ)
    (rate : Tendsto (fun n : ℕ => (k n:ℝ)/n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => Real.log (budget (Fin n) (k n) C)/n) atTop (𝓝 0) := by
  have cn := zero_le_one.trans one
  apply Metric.tendsto_nhds.mpr;intro ε ep
  let a := max 1 (Real.log (2*C/ε))
  have ap : 0<a := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have ex : 2*C/ε≤Real.exp a := by
    calc
      _ = Real.exp (Real.log (2*C/ε)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr (le_max_right ..)
  have cool : C*Real.exp (-a)≤ε/2 := by
    rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
    have := (div_le_iff₀ ep).mp ex;linarith
  have h := (Metric.tendsto_nhds.mp rate) (ε/(2*a)) (by positivity)
  filter_upwards [h,eventually_ge_atTop (1:ℕ)] with n near hn
  have np : 0<(n:ℝ) := by exact_mod_cast hn
  have val := log_budget n (k n) ap.le cn
  have logpos : 0≤Real.log (budget (Fin n) (k n) C) := by
    apply Real.log_nonneg
    have e : (∅:Finset (Fin n))∈small (k n) := by simp [small]
    simpa [budget] using single_le_sum (fun (S : Finset (Fin n)) (_ : S∈small (k n)) => pow_nonneg cn S.card) e
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg logpos np.le),div_lt_iff₀ np]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) np.le),div_lt_div_iff₀ np (by positivity)] at near
  nlinarith [mul_le_mul_of_nonneg_right cool np.le]

theorem shared_linear_gap :
    ∃N:ℕ,∀n≥N,∃P : Cert.Law (Fin n→Fin 4),
      (∀S : Finset (Fin n),S.card≤n/1000000 → ∀w,
        (∑x,P.p x*cylinder S w x)=(1/4:ℝ)^S.card) ∧
      ∀A : Lottery (Fin n×Fin 4) (Fin n→Fin 3),
        (∀r∈A.coins,∀x,(A.policy r).depth PairCertificate.letterTest x≤⌊(9931/5000:ℝ)*n⌋₊) →
        (319/80000:ℝ)*Real.exp (-(48833/1000000:ℝ)*n)≤
        A.mean (fun T => ∑x,P.p x*PairCertificate.wordLoss T x) := by
  obtain ⟨N,H⟩:= linear_independence_gap
  refine ⟨N,?_⟩;intro n hn;obtain ⟨P,marg,h⟩:=H n hn
  refine ⟨P,marg,?_⟩;intro A cap
  rw [←A.mean_const ((319/80000:ℝ)*Real.exp (-(48833/1000000:ℝ)*n))]
  apply A.mono;intro r hr;exact h _ (cap r hr)
#print axioms sublinear_price
#print axioms shared_linear_gap
end
end QueryDiscount.MarginalKernel
