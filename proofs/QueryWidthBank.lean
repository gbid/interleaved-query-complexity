import QueryWidthProfileLimit

namespace QueryDiscount.WidthBank
open MeasureTheory Filter Finset Set
open scoped Topology

/-- An early reserve of optimally prepared rows contributes only its
second-moment error after the smooth serial CDF is applied. -/
theorem preparation {A : Type} [Fintype A] (p z : A → ℝ) (F : ℝ → ℝ)
    {c deriv bound : ℝ} (pos : ∀ i, 0 ≤ p i) (unit : ∑ i,p i=1)
    (centered : ∑ i,p i*z i=0)
    (remainder : ∀ i, |F (c-z i)-F c+deriv*z i| ≤ bound*(z i)^2) :
    |(∑ i,p i*F (c-z i))-F c| ≤ bound*(∑ i,p i*(z i)^2) := by
  have eq : (∑ i,p i*F (c-z i))-F c =
      ∑ i,p i*(F (c-z i)-F c+deriv*z i) := by
    simp only [mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
    have cov : (∑ i,p i*(deriv*z i))=deriv*(∑ i,p i*z i) := by
      rw [mul_sum]; apply sum_congr rfl; intro i _; ring
    rw [cov,centered,mul_zero,add_zero,←sum_mul,unit,one_mul]
  rw [eq]
  calc
    _ ≤ ∑ i,|p i*(F (c-z i)-F c+deriv*z i)| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i,p i*(bound*(z i)^2) := by
      apply sum_le_sum;intro i _
      rw [abs_mul,abs_of_nonneg (pos i)]
      exact mul_le_mul_of_nonneg_left (remainder i) (pos i)
    _ = _ := by rw [mul_sum]; apply sum_congr rfl;intro i _;ring

/-- The terminal payoff minus its hard step has both signs. With a uniform
kernel bound the averaged gain converges to the two one-sided tail areas. -/
theorem signedTails (K : ℕ → ℝ → ℝ) (J : ℝ → ℝ) {B minus plus : ℝ}
    (km : ∀ k, Measurable (K k)) (ji : Integrable J)
    (bound : ∀ k x, |K k x| ≤ B)
    (conv : ∀ᵐ x : ℝ, Tendsto (fun k => K k x) atTop (𝓝 (if x < 0 then minus else plus))) :
    Tendsto (fun k => ∫ x, K k x*J x) atTop
      (𝓝 (minus*(∫ x in Iio 0,J x)+plus*(∫ x in Ici 0,J x))) := by
  have bp : 0 ≤ B := (abs_nonneg _).trans (bound 0 0)
  have bd : Integrable (fun x => B*|J x|) := ji.abs.const_mul B
  have lim := tendsto_integral_of_dominated_convergence (fun x => B*|J x|)
    (F:=fun k x => K k x*J x) (f:=fun x => (if x < 0 then minus else plus)*J x)
    (fun k => (km k).aestronglyMeasurable.mul ji.aestronglyMeasurable) bd
    (fun k => Eventually.of_forall (fun x => by
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul_of_nonneg_right (bound k x) (abs_nonneg _)))
    (conv.mono (fun x hx => hx.mul_const (J x)))
  have eq : (∫ x, (if x < 0 then minus else plus)*J x) =
      minus*(∫ x in Iio 0,J x) + plus*(∫ x in Ici 0,J x) := by
    have piece (x : ℝ) : (if x < 0 then minus else plus)*J x =
        (Iio (0:ℝ)).piecewise (fun z => minus*J z) (fun z => plus*J z) x := by
      by_cases h : x<0 <;> simp [h,Set.piecewise,Set.mem_Iio]
    simp_rw [piece]
    rw [integral_piecewise measurableSet_Iio (ji.const_mul minus).integrableOn
          (ji.const_mul plus).integrableOn,compl_Iio,integral_const_mul,integral_const_mul]
  rwa [eq] at lim

/-- The terminal signed tail coefficient has the sign of the physical
variance-decision determinant, including zero minimum conditional variance. -/
theorem bankFormula {l h a b k : ℝ} (lp : 0<l) (hp : 0<h)
    (ap : 0≤a) (bp : 0<b) (kp : 0<k) :
    l*h*(k*b^2/(a+b)/h^2-k*a^2/(a+b)/l^2) =
      k*(l^2*b^2-h^2*a^2)/(l*h*(a+b)) ∧
    (0 < k*(l^2*b^2-h^2*a^2)/(l*h*(a+b)) ↔ a^2*h^2 < b^2*l^2) := by
  have ab : 0<a+b := by linarith
  constructor
  · field_simp [lp.ne',hp.ne',ab.ne']
  · rw [div_pos_iff_of_pos_right (by positivity),mul_pos_iff_of_pos_left kp,sub_pos]
    rw [mul_comm (a^2),mul_comm (b^2)]

/-- Converting normalized rare-tag CDF gain to physical budget units yields
the smaller of the width and rare-mass square-root scales. -/
theorem rareScale {p α : ℝ} (pp : 0<p) :
    Real.sqrt p * Real.sqrt (min (α/p) 1) = min (Real.sqrt α) (Real.sqrt p) := by
  by_cases h : α≤p
  · rw [min_eq_left ((div_le_one pp).2 h),min_eq_left (Real.sqrt_le_sqrt h),
        ←Real.sqrt_mul pp.le]
    congr 1
    field_simp
  · rw [min_eq_right ((one_le_div pp).2 (le_of_not_ge h)),Real.sqrt_one,mul_one,
        min_eq_right (Real.sqrt_le_sqrt (le_of_not_ge h))]

/-- For the physical rare-tag variance pair, the held-bank certificate
continues to have a positive limiting coefficient as the tag becomes rare. -/
theorem rareBankLimit {a v : ℝ} (ap : 0<a) (vp : 0<v) :
    Tendsto (fun p : ℝ => (a*Real.sqrt (1-p))/Real.sqrt (a^2*(1-p)+v)*Real.sqrt v)
      (𝓝 0) (𝓝 (a/Real.sqrt (a^2+v)*Real.sqrt v)) := by
  have smooth : ContinuousAt (fun p : ℝ => (a*Real.sqrt (1-p))/Real.sqrt (a^2*(1-p)+v)*Real.sqrt v) 0 := by
    fun_prop (disch := (norm_num; positivity))
  simpa using smooth.tendsto

#print axioms preparation
#print axioms signedTails
#print axioms bankFormula
#print axioms rareScale
#print axioms rareBankLimit
end QueryDiscount.WidthBank
