import QueryWidthBank
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace QueryDiscount.WidthCoefficient
open Filter MeasureTheory Set
open scoped Topology

/-- At the root cutoff a random terminal budget shift costs its first moment.
The derivative is required only at zero, and the global increment bound
allows shifts with infinite support. -/
theorem randomShiftDerivative {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : ℝ → ℝ) (X : Ω → ℝ) (t : ℕ → ℝ) {v L : ℝ}
    (der : HasDerivAt F v 0) (fm : Measurable F) (xi : Integrable X μ)
    (lip : ∀ a, |F a-F 0| ≤ L*|a|)
    (tp : ∀ n, 0<t n) (tz : Tendsto t atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, (F (t n*X ω)-F 0)/t n ∂μ) atTop
      (𝓝 (v * ∫ ω, X ω ∂μ)) := by
  have tr : Tendsto t atTop (𝓝[≠] (0:ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨tz,Eventually.of_forall (fun n => ne_of_gt (tp n))⟩
  have pc (ω : Ω) : Tendsto (fun n => (F (t n*X ω)-F 0)/t n) atTop (𝓝 (v*X ω)) := by
    have d : HasDerivAt (fun u : ℝ => F (u*X ω)) (v*X ω) 0 := by
      have d0 : HasDerivAt F v (id (0:ℝ)*X ω) := by simpa using der
      have h := d0.comp 0 ((hasDerivAt_id (0:ℝ)).mul_const (X ω))
      simpa [Function.comp_def] using h
    simpa [div_eq_inv_mul, smul_eq_mul, Function.comp_def] using d.tendsto_slope_zero.comp tr
  have ms (n : ℕ) : AEStronglyMeasurable (fun ω => (F (t n*X ω)-F 0)/t n) μ :=
    (((fm.comp_aemeasurable (xi.aemeasurable.const_mul (t n))).sub_const _).div_const _).aestronglyMeasurable
  have bd (n : ℕ) (ω : Ω) : ‖(F (t n*X ω)-F 0)/t n‖ ≤ L*|X ω| := by
    rw [Real.norm_eq_abs,abs_div,abs_of_pos (tp n),div_le_iff₀ (tp n)]
    simpa [abs_mul,abs_of_pos (tp n),mul_assoc,mul_comm,mul_left_comm] using lip (t n*X ω)
  have h := tendsto_integral_of_dominated_convergence (fun ω => L*|X ω|) ms
    (xi.abs.const_mul L) (fun n => Eventually.of_forall (bd n)) (Eventually.of_forall pc)
  simpa [integral_const_mul] using h

/-- Selecting a continuation on a recovery hit retains the centered serial
baseline on the complement, so the loss is proportional to the gain. -/
theorem recoveryPayment {ι : Type*} [Fintype ι] [DecidableEq ι] (p serial : ι → ℝ) (hit : Finset ι)
    {value base error slack ε : ℝ} (pos : ∀ i, 0≤p i)
    (unit : ∑ i,p i=1) (gain : base≤value) (slackPos : 0≤slack)
    (freq : 1-ε≤∑ i ∈ hit,p i)
    (near : ∀ i∈hit, serial i≤base+slack)
    (avg : base-error≤∑ i,p i*serial i) :
    base+(1-ε)*(value-base)-error-slack ≤
      ∑ i,p i*(if i∈hit then value else serial i) := by
  classical
  have small : ∑ i∈hit,p i≤1 := unit ▸ Finset.sum_le_univ_sum_of_nonneg pos
  have add := Finset.sum_le_sum (s:=hit) (fun i hi =>
    mul_le_mul_of_nonneg_left (show value-base-slack≤value-serial i by linarith [near i hi]) (pos i))
  rw [← Finset.sum_mul] at add
  have split : (∑ i,p i*(if i∈hit then value else serial i)) =
      (∑ i,p i*serial i)+(∑ i∈hit,p i*(value-serial i)) := by
    have convertSum : (∑ i∈hit,p i*(value-serial i)) =
        ∑ i, if i∈hit then p i*(value-serial i) else 0 := by
      rw [← Finset.sum_filter];simp
    rw [convertSum]
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : i∈hit <;> simp [h]
    ring
  rw [split]
  nlinarith only [avg,add,mul_le_mul_of_nonneg_right freq (sub_nonneg.mpr gain),
    mul_le_mul_of_nonneg_right small slackPos]

noncomputable def tailMass (m R s : ℝ) (j : ℕ) := 2*m/(s*R^4)*(1/16:ℝ)^j
def tailShift (R s : ℝ) (j : ℕ) := 4*R*s*(2:ℝ)^j

theorem dyadicMass (m : ℝ) {R s : ℝ} (rp : 0<R) (sp : 0<s) :
    HasSum (tailMass m R s) (32*m/(15*s*R^4)) := by
  convert (hasSum_geometric_of_lt_one (r:=(1/16:ℝ)) (by norm_num) (by norm_num)).mul_left
    (2*m/(s*R^4)) using 1
  · rfl
  · field_simp;ring

theorem dyadicMean (m : ℝ) {R s : ℝ} (rp : 0<R) (sp : 0<s) :
    HasSum (fun j => tailMass m R s j * tailShift R s j) (64*m/(7*R^3)) := by
  convert (hasSum_geometric_of_lt_one (r:=(1/8:ℝ)) (by norm_num) (by norm_num)).mul_left
    (8*m/R^3) using 1
  · funext j
    unfold tailMass tailShift
    have h : (1/8:ℝ)^j = (1/16:ℝ)^j * (2:ℝ)^j := by rw [←mul_pow];norm_num
    rw [h];field_simp;ring
  · field_simp;ring

/-- A single atom in its own annulus repairs the entire fourth-power
deficit there. The first-moment cost is summable by dyadicMean. -/
theorem annulusRepair {m R s y : ℝ} (mp : 0≤m) (rp : 0<R) (sp : 0<s)
    (j : ℕ) (lo : (2:ℝ)^j*R≤y) (hi : y≤2*(2:ℝ)^j*R) :
    2*s*y≤tailShift R s j ∧ m/(s*y^4)≤tailMass m R s j / 2 := by
  have power : (0:ℝ)<2^j := by positivity
  have ypos : 0<y := lt_of_lt_of_le (mul_pos power rp) lo
  constructor
  · unfold tailShift
    nlinarith only [mul_le_mul_of_nonneg_left hi sp.le]
  · have hh := pow_le_pow_left₀ (mul_nonneg power.le rp.le) lo 4
    have eq : ((2:ℝ)^j*R)^4 = (16:ℝ)^j*R^4 := by
      rw [mul_pow,←pow_mul,pow_mul'];norm_num
    rw [eq] at hh
    unfold tailMass
    rw [one_div_pow]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left hh mp]

#print axioms randomShiftDerivative
#print axioms recoveryPayment
#print axioms dyadicMass
#print axioms dyadicMean
#print axioms annulusRepair
end QueryDiscount.WidthCoefficient
