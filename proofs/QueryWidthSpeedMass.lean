import QueryWidthGain
import Mathlib.MeasureTheory.Measure.Prod

namespace QueryDiscount.WidthSpeedMass
open MeasureTheory
open scoped ENNReal

/-- A reversible transition density preserves the (possibly infinite) speed
measure. Nonnegative rewards permit the two integrations even on the whole line. -/
theorem invariant (p : ℝ × ℝ → ℝ≥0∞) (m g : ℝ → ℝ≥0∞)
    (pm : Measurable p) (mm : Measurable m) (gm : Measurable g)
    (balance : ∀ x y, m x*p (x,y) = m y*p (y,x))
    (law : ∀ y, ∫⁻ x, p (y,x) = 1) :
    (∫⁻ x, m x*(∫⁻ y, p (x,y)*g y)) = ∫⁻ y, m y*g y := by
  calc
    _ = ∫⁻ x, ∫⁻ y, m x*(p (x,y)*g y) := by
      apply lintegral_congr; intro x
      rw [lintegral_const_mul]; fun_prop
    _ = ∫⁻ y, ∫⁻ x, m x*(p (x,y)*g y) := by
      apply lintegral_lintegral_swap
      change AEMeasurable (fun z : ℝ×ℝ => m z.1*(p z*g z.2)) _
      fun_prop
    _ = ∫⁻ y, m y*g y := by
      apply lintegral_congr; intro y
      have eq (x : ℝ) : m x*(p (x,y)*g y)=(m y*g y)*p (y,x) := by
        rw [←mul_assoc,balance]; ac_rfl
      simp_rw [eq]
      rw [lintegral_const_mul,law,mul_one]; fun_prop

/-- Positive dilations preserve the sign of a centered budget. The speed
density is constant on each of the two half-lines. -/
theorem dilation (m g : ℝ → ℝ≥0∞) (mm : Measurable m) (gm : Measurable g)
    {s : ℝ} (pos : 0 < s) (hom : ∀ y, m (y/s)=m y) :
    (∫⁻ y, m y*g (y/s)) = ENNReal.ofReal s*(∫⁻ y, m y*g y) := by
  let f (z : ℝ) := m z*g z
  have fm : Measurable f := mm.mul gm
  have eq (y : ℝ) : m y*g (y/s) = f (s⁻¹*y) := by
    rw [show s⁻¹*y = y/s by ring]
    change _ = m (y/s)*g (y/s)
    rw [hom]
  simp_rw [eq]
  rw [←lintegral_map fm (measurable_const_mul _),Real.map_volume_mul_left (inv_ne_zero pos.ne'),
    inv_inv,abs_of_pos pos,lintegral_smul_measure]
  rfl

/-- An eligible suffix with scale s makes its integrated excess worth at
least s times its value on the original scale. -/
theorem suffixMass (p : ℝ × ℝ → ℝ≥0∞) (m g wide : ℝ → ℝ≥0∞)
    (pm : Measurable p) (mm : Measurable m) (gm : Measurable g)
    (balance : ∀ x y, m x*p (x,y) = m y*p (y,x))
    (law : ∀ y, ∫⁻ x, p (y,x) = 1)
    {s : ℝ} (pos : 0 < s) (hom : ∀ y, m (y/s)=m y)
    (prefixBound : ∀ x, (∫⁻ y, p (x,y)*g (y/s)) ≤ wide x) :
    ENNReal.ofReal s*(∫⁻ y, m y*g y) ≤ ∫⁻ x, m x*wide x := by
  rw [←dilation m g mm gm pos hom]
  let f := fun y : ℝ => g (y/s)
  have fm : Measurable f := gm.comp (measurable_id.div_const s)
  change (∫⁻ y, m y*f y) ≤ _
  rw [←invariant p m f pm mm fm balance law]
  apply lintegral_mono; intro x
  exact mul_le_mul_right (prefixBound x) (m x)

noncomputable def raised (l h x : ℝ) := if x < 0 then h else l

noncomputable def density (φ : ℝ → ℝ) (l h c y : ℝ) :=
  let u := c / raised l h c
  let v := y / raised l h y
  let skew := (h-l)/(h+l)
  (φ (v-u)+(if y < 0 then -skew else skew)*φ (|u|+|v|)) / raised l h y

/-- This identity applies to the actual oscillating Brownian formula with any
even heat kernel, independent of the variance time parameter. -/
theorem detailedBalance (φ : ℝ → ℝ) (even : ∀ z, φ (-z) = φ z)
    {l h : ℝ} (lp : 0 < l) (hp : 0 < h) (c y : ℝ) :
    density φ l h c y / (raised l h c)^2 = density φ l h y c / (raised l h y)^2 := by
  have swap (a b : ℝ) : φ (a-b) = φ (b-a) := by
    rw [←even (a-b),neg_sub]
  have tot : h+l ≠ 0 := by positivity
  by_cases cs : c < 0 <;> by_cases ys : y < 0
  · simp only [density,raised,cs,ys,ite_true]
    rw [swap (y/h) (c/h),add_comm |c/h| |y/h|]
  · have a := (div_neg_of_neg_of_pos cs hp).le
    have b := div_nonneg (le_of_not_gt ys) lp.le
    simp only [density,raised,cs,ys,ite_true,ite_false,abs_of_nonpos a,abs_of_nonneg b]
    have arg : -(c/h)+y/l = y/l-c/h := by ring
    rw [arg,show y/l+ -(c/h)=y/l-c/h by ring,swap (c/h) (y/l)]
    field_simp [lp.ne',hp.ne',tot]
    ring
  · have a := div_nonneg (le_of_not_gt cs) lp.le
    have b := (div_neg_of_neg_of_pos ys hp).le
    simp only [density,raised,cs,ys,ite_true,ite_false,abs_of_nonneg a,abs_of_nonpos b]
    have arg : c/l+ -(y/h) = c/l-y/h := by ring
    rw [arg,show -(y/h)+c/l=c/l-y/h by ring,swap (y/h) (c/l)]
    field_simp [lp.ne',hp.ne',tot]
    ring
  · simp only [density,raised,cs,ys,ite_false]
    rw [swap (y/l) (c/l),add_comm |c/l| |y/l|]

/-- At the interface the two one-sided densities, when divided by the speed
density, induce precisely the same spatial rank-one profile. -/
theorem interface {l h v : ℝ} (lp : 0 < l) (hp : 0 < h) :
    ((1+(h-l)/(h+l))*v/l)*l^2 = l*h*(2*v/(l+h)) ∧
    ((1-(h-l)/(h+l))*v/h)*h^2 = l*h*(2*v/(l+h)) := by
  constructor <;> field_simp [lp.ne',hp.ne', (by positivity : l+h≠0),(by positivity : h+l≠0)] <;> ring

theorem normalization {l h : ℝ} (lp : 0 < l) (hp : 0 < h) :
    h/(l+h)/h^2 + l/(l+h)/l^2 = 1/(l*h) := by
  field_simp [lp.ne',hp.ne', (by positivity : l+h≠0)]

#print axioms invariant
#print axioms dilation
#print axioms suffixMass
#print axioms detailedBalance
#print axioms interface
#print axioms normalization
end QueryDiscount.WidthSpeedMass
