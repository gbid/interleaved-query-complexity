import QueryPacketShift
import QueryWidthClockRepair

namespace QueryDiscount.WidthGain
open Set MeasureTheory ProbabilityTheory

/-- A fixed gain on a normalized margin interval yields gain proportional to
the interval's spatial scale. The density is in the original coordinates. -/
theorem localGain (gap density : ℝ → ℝ) {a b scale g m : ℝ}
    (scalePos : 0 < scale) (ab : a ≤ b) (gp : 0 ≤ g) (mp : 0 ≤ m)
    (nonneg : ∀ x, 0 ≤ gap (x/scale)*density x)
    (gapLower : ∀ y ∈ Icc a b, g ≤ gap y)
    (densityLower : ∀ x ∈ Icc (scale*a) (scale*b), m ≤ density x)
    (intg : Integrable (fun x => gap (x/scale)*density x)) :
    scale*((b-a)*(g*m)) ≤ ∫ x, gap (x/scale)*density x := by
  let s := Icc (scale*a) (scale*b)
  have each (x : ℝ) (hx : x ∈ s) : g*m ≤ gap (x/scale)*density x := by
    have mem : x/scale ∈ Icc a b :=
      ⟨(le_div_iff₀ scalePos).2 (by simpa [mul_comm] using hx.1),
       (div_le_iff₀ scalePos).2 (by simpa [mul_comm] using hx.2)⟩
    exact mul_le_mul (gapLower _ mem) (densityLower _ hx) mp (gp.trans (gapLower _ mem))
  have small := setIntegral_ge_of_const_le_real (μ:=volume) (s:=s)
    measurableSet_Icc (isCompact_Icc.measure_lt_top).ne each intg.integrableOn
  have large := setIntegral_le_integral (s:=s) intg (Filter.Eventually.of_forall nonneg)
  have width : volume.real s = scale*b-scale*a :=
    Real.volume_real_Icc_of_le (mul_le_mul_of_nonneg_left ab scalePos.le)
  rw [width] at small
  nlinarith only [small,large]

/-- The terminal slack is a folded *independent* normal shift. Its mean
costs one horizontal Lipschitz constant even when previous actions adapt. -/
theorem foldedShift (F : ℝ → ℝ) {c a scale L γ : ℝ}
    (ap : 0 ≤ a) (sp : 0 < scale) (lip : ∀ x y, |F x-F y| ≤ L*|x-y|)
    (dilation : F (c/scale) ≤ F c+γ)
    (intF : Integrable (fun z : ℝ => F ((c+a*|z|)/scale)) (gaussianReal 0 1)) :
    (∫ z, F ((c+a*|z|)/scale) ∂gaussianReal 0 1) ≤
      F c+γ+(L*(a/scale))*(∫ z : ℝ, |z| ∂gaussianReal 0 1) := by
  have idInt : Integrable id (gaussianReal 0 1) :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by simp))
  have absInt : Integrable (fun z : ℝ => |z|) (gaussianReal 0 1) := by
    simpa [Real.norm_eq_abs] using idInt.norm
  let A := L*(a/scale)
  have each (z : ℝ) : F ((c+a*|z|)/scale) ≤ (F c+γ)+A*|z| := by
    have h := (abs_le.mp (lip ((c+a*|z|)/scale) (c/scale))).2
    have eq : (c+a*|z|)/scale-c/scale=(a/scale)*|z| := by ring
    rw [eq,abs_of_nonneg (mul_nonneg (div_nonneg ap sp.le) (abs_nonneg z))] at h
    dsimp [A]
    nlinarith only [h,dilation]
  have z := integral_mono intF ((integrable_const (F c+γ)).add (absInt.const_mul A)) each
  simpa [A,integral_add (integrable_const (μ:=gaussianReal 0 1) (F c+γ)) (absInt.const_mul A),
    integral_const_mul] using z

#print axioms localGain
#print axioms foldedShift
end QueryDiscount.WidthGain
