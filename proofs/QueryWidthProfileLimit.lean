import QueryWidthGain
import Mathlib.MeasureTheory.Integral.DominatedConvergence

namespace QueryDiscount.WidthProfileLimit
open MeasureTheory Filter Set
open scoped Topology

/-- A pointwise one-sided bound and matching limiting mass force two-sided
L¹ convergence on a possibly infinite measure space. -/
theorem rigidity {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (g : ℕ → Ω → ℝ) (f : Ω → ℝ) (fi : Integrable f μ)
    (gi : ∀ n, Integrable (g n) μ) (fp : ∀ x, 0 ≤ f x) (gp : ∀ n x, 0 ≤ g n x)
    (lower : ∀ x ε, 0<ε → ∀ᶠ n in atTop, f x-ε ≤ g n x)
    (mass : Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ))) :
    Tendsto (fun n => ∫ x, |g n x-f x| ∂μ) atTop (𝓝 0) := by
  let d (n : ℕ) (x : Ω) := max (f x-g n x) 0
  have sm (n : ℕ) : AEStronglyMeasurable (d n) μ :=
    (fi.aestronglyMeasurable.sub (gi n).aestronglyMeasurable).sup aestronglyMeasurable_const
  have bound (n : ℕ) (x : Ω) : ‖d n x‖ ≤ f x := by
    change ‖max (f x-g n x) 0‖ ≤ f x
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right ..)]
    exact max_le (by linarith [gp n x]) (fp x)
  have di (n : ℕ) : Integrable (d n) μ :=
    fi.mono' (sm n) (Eventually.of_forall (bound n))
  have small (x : Ω) : Tendsto (fun n => d n x) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr; intro ε ep
    filter_upwards [lower x (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (le_max_right ..)]
    exact max_lt (by linarith) ep
  have zero : Tendsto (fun n => ∫ x, d n x ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence f sm fi
      (fun n => Eventually.of_forall (bound n)) (Eventually.of_forall small)
  have eq (n : ℕ) : (∫ x, |g n x-f x| ∂μ) =
      (∫ x, g n x ∂μ)-(∫ x, f x ∂μ)+2*(∫ x, d n x ∂μ) := by
    have e (x : Ω) : |g n x-f x| = (g n x-f x)+2*d n x := by
      dsimp [d]
      by_cases h : f x ≤ g n x
      · rw [abs_of_nonneg (by linarith),max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos (by linarith),max_eq_left (by linarith)]; ring
    simp_rw [e]
    have subInt : Integrable (fun x => g n x-f x) μ := (gi n).sub fi
    have mulInt : Integrable (fun x => 2*d n x) μ := (di n).const_mul 2
    rw [integral_add subInt mulInt,integral_sub (gi n) fi,integral_const_mul]
  simp_rw [eq]
  simpa using (mass.sub_const (∫ x, f x ∂μ)).add (zero.const_mul 2)

/-- The diffusion exit distribution yields this division-free inequality on
three ordered success percentiles. -/
def Chords (f : ℝ → ℝ) : Prop :=
  ∀ a b c, 0≤a → a≤b → b≤c → c≤1 →
    (c-b)*f a+(b-a)*f c ≤ (c-a)*f b

theorem interiorSlope (f : ℝ → ℝ) (chord : Chords f) {B d x y : ℝ}
    (xd : d≤x) (yd : y≤1-d) (dp : 0<d) (ord : x≤y) (limit : ∀ z ∈ Icc 0 1, 0≤f z ∧ f z≤B) :
    d*|f y-f x| ≤ B*(y-x) := by
  have xm : x ∈ Icc 0 1 := ⟨by linarith,by linarith⟩
  have ym : y ∈ Icc 0 1 := ⟨by linarith,by linarith⟩
  have zero := (limit 0 ⟨le_rfl,by norm_num⟩).1
  have one := (limit 1 ⟨by norm_num,le_rfl⟩).1
  have a := chord 0 x y le_rfl xm.1 ord ym.2
  have b := chord x y 1 xm.1 ord ym.2 le_rfl
  by_cases inc : f x ≤ f y
  · rw [abs_of_nonneg (sub_nonneg.mpr inc)]
    nlinarith only [a,mul_nonneg (sub_nonneg.mpr ord) zero,
      mul_nonneg (sub_nonneg.mpr xd) (sub_nonneg.mpr inc),
      mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr (limit x xm).2)]
  · rw [abs_of_nonpos (by linarith)]
    nlinarith only [b,mul_nonneg (sub_nonneg.mpr ord) one,
      mul_nonneg (show 0≤(1-y)-d by linarith) (show 0≤f x-f y by linarith),
      mul_nonneg (sub_nonneg.mpr ord) (sub_nonneg.mpr (limit y ym).2)]

/-- Concavity controls narrow possible spikes at either percentile endpoint. -/
theorem edges (f : ℝ → ℝ) (chord : Chords f) (pos : ∀ x ∈ Icc 0 1, 0≤f x)
    {u d : ℝ} (dp : 0≤d) (dh : d≤1) (up : 0≤u) (uh : u≤1) :
    (u≤d → (1-d)*f u≤f d) ∧ (1-d≤u → (1-d)*f u≤f (1-d)) := by
  have f₀ := pos 0 ⟨le_rfl,by norm_num⟩
  have f₁ := pos 1 ⟨by norm_num,le_rfl⟩
  constructor
  · intro h
    have a := chord u d 1 up h dh le_rfl
    nlinarith only [a,mul_nonneg (sub_nonneg.mpr h) f₁,
      mul_nonneg up (pos d ⟨dp,dh⟩)]
  · intro h
    have a := chord 0 (1-d) u le_rfl (by linarith) h uh
    nlinarith only [a,mul_nonneg (sub_nonneg.mpr h) f₀,
      mul_nonneg (sub_nonneg.mpr uh) (pos (1-d) ⟨by linarith,by linarith⟩)]

/-- A martingale in percentile scale and a supermartingale excess at exit
give its precise three-point chord inequality. -/
theorem exitChord (f : ℝ → ℝ) {a b c q : ℝ} (ord : a≤c)
    (barycenter : b=(1-q)*a+q*c) (super : (1-q)*f a+q*f c ≤ f b) :
    (c-b)*f a + (b-a)*f c ≤ (c-a)*f b := by
  calc
    _ = (c-a)*((1-q)*f a+q*f c) := by rw [barycenter]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left super (sub_nonneg.mpr ord)

/-- A finite success quantile lives on the integer budget grid. Strict
failure under the lower test and success under the upper test lose at most
one extra raw query when recovering a real location. -/
theorem integerQuantile (P : ℤ → ℝ) (q : ℤ) {u x e : ℝ}
    (least : ∀ k, u≤P k ↔ q≤k)
    (low : ∀ k : ℤ, (k:ℝ)≤x-e → P k<u)
    (high : ∀ k : ℤ, x+e≤(k:ℝ) → u≤P k) :
    |(q:ℝ)-x| ≤ e+1 := by
  have above := (least ⌈x+e⌉).mp (high _ (Int.le_ceil _))
  have below : ⌊x-e⌋ < q := by
    by_contra! h
    exact (not_lt_of_ge ((least _).mpr h)) (low _ (Int.floor_le _))
  have upper : (q:ℝ) ≤ (⌈x+e⌉ : ℤ) := by exact_mod_cast above
  have lower : (⌊x-e⌋ : ℝ) + 1 ≤ q := by exact_mod_cast (Int.add_one_le_iff.mpr below)
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x-e)],
                    by linarith [Int.ceil_lt_add_one (x+e)]⟩

#print axioms rigidity
#print axioms interiorSlope
#print axioms edges
#print axioms exitChord
#print axioms integerQuantile
end QueryDiscount.WidthProfileLimit
