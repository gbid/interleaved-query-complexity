import QueryCertPhysical
import QueryCertZero
namespace QueryDiscount.Cert
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
theorem failure_limit (M : Model X Q Z) (mp : ∀x,0<M.mass x) (norm : ∑x,M.mass x=1)
    {t : ℝ} (tp : 0≤t) (one : 0<curve M t 1) :
    Tendsto (fun n : ℕ => -Real.log (1-bestSuccess M t n)/n) atTop (𝓝 (rate M t)) := by
  classical
  let m := univ.inf' (univ_nonempty : (univ:Finset X).Nonempty) M.mass
  obtain ⟨x,_,e⟩ := exists_mem_eq_inf' (univ_nonempty : (univ:Finset X).Nonempty) M.mass
  have pos : 0<m := by change 0<univ.inf' _ M.mass;rw [e];exact mp x
  have fl (x) : m≤M.mass x := inf'_le _ (mem_univ x)
  have c := cert_limit M norm tp one
  have hi := c.add (tendsto_const_div_atTop_nhds_zero_nat (-Real.log m))
  simp only [add_zero] at hi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' c hi
  · filter_upwards [eventually_gt_atTop 0] with n hn
    obtain ⟨l,u⟩ := sandwich M pos.le fl norm tp n
    have p := positive M tp one n hn
    have ep := (mul_pos pos p).trans_le l
    exact div_le_div_of_nonneg_right (neg_le_neg (Real.log_le_log ep u)) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have p := positive M tp one n hn
    have l := Real.log_le_log (mul_pos pos p) (sandwich M pos.le fl norm tp n).1
    rw [Real.log_mul pos.ne' p.ne'] at l
    change _≤-Real.log (curve M t n)/n + -Real.log m/n
    rw [←add_div];exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
theorem all_budgets (M : Model X Q Z) (mp : ∀x,0<M.mass x) (norm : ∑x,M.mass x=1)
    {t : ℝ} (tp : 0≤t) :
    (curve M t 1=0 ∧ ∀n,bestSuccess M t n=1) ∨
      (0<curve M t 1 ∧ Tendsto (fun n : ℕ => -Real.log (1-bestSuccess M t n)/n) atTop (𝓝 (rate M t))) := by
  have nonneg : 0≤curve M t 1 := (c_bounds M norm 1 _).1
  rcases nonneg.eq_or_lt with z|p
  · have eq : curve M t 1=0 := z.symm
    refine Or.inl ⟨eq,fun n => ?_⟩
    have s := sandwich M (m:=0) le_rfl (fun x => (mp x).le) norm tp n
    rw [zero_all M norm tp eq n] at s;linarith
  · exact Or.inr ⟨p,failure_limit M mp norm tp p⟩
#print axioms all_budgets
end QueryDiscount.Cert
