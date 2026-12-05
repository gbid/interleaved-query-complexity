import QueryExponent

namespace QueryDiscount
open Filter Finset
open scoped Topology BigOperators
theorem sandwich_exponent (P : ℕ → ℝ) {H C : ℝ} (hp : 0<H) (cp : 0<C) (D : ℕ)
    (bounds : ∀ n : ℕ,0<n → P n ≤ H^n ∧ H^n ≤ (n+1:ℝ)^D*C*P n) :
    Tendsto (fun n : ℕ => Real.log (P n)/(n:ℝ)) atTop (𝓝 (Real.log H)) := by
  have shift : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have loggap : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp shift
  have loss : Tendsto (fun n : ℕ => ((D:ℝ)*Real.log ((n:ℝ)+1)+Real.log C)/n) atTop (𝓝 0) := by
    simpa [add_div,mul_div_assoc] using (loggap.const_mul (D:ℝ)).add (tendsto_const_div_atTop_nhds_zero_nat (Real.log C))
  have ev : ∀ᶠ n : ℕ in atTop,0<n := eventually_gt_atTop 0
  have bound : ∀ᶠ n : ℕ in atTop, Real.log H-((D:ℝ)*Real.log ((n:ℝ)+1)+Real.log C)/n ≤ Real.log (P n)/n ∧
      Real.log (P n)/n ≤ Real.log H := by
    filter_upwards [ev] with n hn
    obtain ⟨le,ge⟩ := bounds n hn
    have non : 0<P n := by
      by_contra! h
      have c := mul_nonpos_of_nonneg_of_nonpos (show 0≤(n+1:ℝ)^D*C by positivity) h
      linarith [pow_pos hp n]
    have npos : (0:ℝ)<n := Nat.cast_pos.mpr hn
    have lo := Real.log_le_log (pow_pos hp n) ge
    have hi := Real.log_le_log non le
    rw [Real.log_mul (by positivity) non.ne',Real.log_mul (by positivity) cp.ne',Real.log_pow,Real.log_pow] at lo
    rw [Real.log_pow] at hi
    constructor
    · apply (le_div_iff₀ npos).mpr;rw [sub_mul,div_mul_cancel₀ _ npos.ne'];linarith
    · apply (div_le_iff₀ npos).mpr;linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' _ tendsto_const_nhds (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2)
  simpa using tendsto_const_nhds.sub loss

variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z]
theorem reliability (M : Model X Q Z) (norm : ∑x,M.mass x=1) (total : ∀x,∃z,M.valid x z=true)
    {t : ℝ} (tp : 0≤t) :
    ∃ s : ℝ,0≤s ∧ (∀ r : ℝ,0≤r → envelope M univ t s ≤ envelope M univ t r) ∧
      Tendsto (fun n : ℕ => Real.log (bestSuccess M t n)/(n:ℝ)) atTop (𝓝 (Real.log (envelope M univ t s))) := by
  obtain ⟨s,H,C,D,sp,hp,cp,rfl,low,h⟩ := exact_exponent M norm total tp
  exact ⟨s,sp,low,sandwich_exponent _ hp cp D h⟩
#print axioms reliability
end QueryDiscount
