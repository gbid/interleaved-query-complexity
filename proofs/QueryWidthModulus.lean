import QueryStockCells
import QueryPacketQuadrature
namespace QueryDiscount.WidthModulus
open MeasureTheory Set QueryDiscount.WidthCoefficient

theorem dyadicSecond (m : ℝ) {R s : ℝ} (rp : 0<R) (sp : 0<s) :
    HasSum (fun j => tailMass m R s j * (tailShift R s j)^2) (128*m*s/(3*R^2)) := by
  convert (hasSum_geometric_of_lt_one (r:=(1/4:ℝ)) (by norm_num) (by norm_num)).mul_left
    (32*m*s/R^2) using 1
  · funext j
    unfold tailMass tailShift
    have h : (1/4:ℝ)^j = (1/16:ℝ)^j * ((2:ℝ)^j)^2 := by
      rw [←pow_mul,pow_mul',←mul_pow];norm_num
    rw [h];field_simp;ring
  · field_simp;ring

/-- Only compact mass of the lower witness is needed. A pointwise interface
density estimate uniform in the starting margin produces uniform lower error. -/
theorem compactKernel (μ : Measure ℝ) (m g K : ℝ→ℝ) {v err : ℝ}
    (kg : Integrable (fun z => K z * g z) μ)
    (mg : Integrable (fun z => m z * g z) μ) (gi : Integrable g μ)
    (gp : ∀ z, 0≤g z) (point : ∀ z, v*m z-err ≤ K z) :
    v*(∫ z, m z*g z ∂μ) - err*(∫ z,g z ∂μ) ≤ ∫ z,K z*g z ∂μ := by
  have lower := integral_mono ((mg.const_mul v).sub (gi.const_mul err)) kg
    (fun z => show v*(m z*g z)-err*g z≤K z*g z by
      nlinarith only [mul_le_mul_of_nonneg_right (point z) (gp z)])
  simpa only [Pi.sub_apply,integral_sub (mg.const_mul v) (gi.const_mul err),integral_const_mul] using lower

/-- Turn upper and lower certificates with a certified coefficient gap into
a global two-term modulus for the translated payoff. -/
theorem assemble {S F translated C lo hi deriv L w eps upper lower remainder : ℝ}
    (wp : 0≤w) (d0 : 0≤deriv) (dL : deriv≤L) (ord : lo≤C ∧ C≤hi)
    (gap : (hi-lo)*L≤eps)
    (ub : S-F≤hi*deriv*w+upper*w^2)
    (lb : lo*deriv*w-lower*w^2≤S-F)
    (tay : |translated-F-C*deriv*w|≤remainder*w^2) :
    |S-translated|≤eps*w+(max lower upper+remainder)*w^2 := by
  have hl := mul_le_mul_of_nonneg_right (show C-lo≤hi-lo by linarith [ord.2]) d0
  have hu := mul_le_mul_of_nonneg_right (show hi-C≤hi-lo by linarith [ord.1]) d0
  have hd := mul_le_mul_of_nonneg_left dL (sub_nonneg.mpr (ord.1.trans ord.2))
  have a := mul_le_mul_of_nonneg_right ((hl.trans hd).trans gap) wp
  have b := mul_le_mul_of_nonneg_right ((hu.trans hd).trans gap) wp
  have lm := mul_le_mul_of_nonneg_right (le_max_left lower upper) (sq_nonneg w)
  have um := mul_le_mul_of_nonneg_right (le_max_right lower upper) (sq_nonneg w)
  rw [abs_le] at tay ⊢
  constructor <;> nlinarith only [a,b,ub,lb,lm,um,tay.1,tay.2]


/-- A finite observed Gaussian prefix, including paths that abort at an
arbitrary depth. A cutoff leaf supplies its continuation value. The choice
at each node will be optimized separately at every observed budget. -/
inductive Prefix where
  | cutoff (clock : ℝ) (payoff : ℝ→ℝ) (good : PacketQuadrature.Good payoff)
  | choose (clock : ℝ) (n : ℕ) (law : Fin (n+1)→PacketQuadrature.Law)
      (child : Fin (n+1)→Prefix)

def Prefix.clock : Prefix→ℝ
  | .cutoff s .. => s
  | .choose s .. => s

private theorem translateIntegrable (p : PacketQuadrature.Law) {f : ℝ→ℝ}
    (good : PacketQuadrature.Good f) (x : ℝ) :
    Integrable (fun z => f (x-z)) (p : Measure ℝ) := by
  apply (integrable_const (1:ℝ)).mono'
  · exact (good.1.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun z => by
      simpa [Real.norm_eq_abs,abs_of_nonneg (good.2 (x-z)).1] using (good.2 (x-z)).2)

noncomputable def Prefix.value : Prefix→{f : ℝ→ℝ // PacketQuadrature.Good f}
  | .cutoff _ f good => ⟨f,good⟩
  | .choose _ _ p child => by
      let g j := (child j).value
      let a j := PacketQuadrature.avg (p j) (g j).1
      refine ⟨fun x => Finset.univ.sup' Finset.univ_nonempty (fun j => a j x), ?_, ?_⟩
      · intro x y h
        apply Finset.sup'_le
        intro j _
        have step : a j x≤a j y :=
          integral_mono (translateIntegrable _ (g j).2 x) (translateIntegrable _ (g j).2 y)
            (fun z => (g j).2.1 (by linarith))
        exact step.trans (Finset.le_sup' (s:=Finset.univ) (fun i => a i y) (Finset.mem_univ _))
      · intro x
        constructor
        · have step : 0≤a 0 x := integral_nonneg (fun z => ((g 0).2.2 (x-z)).1)
          exact step.trans (Finset.le_sup' (s:=Finset.univ) (fun i => a i x) (Finset.mem_univ _))
        · apply Finset.sup'_le
          intro j _
          simpa [a,PacketQuadrature.avg] using
            integral_mono (translateIntegrable _ (g j).2 x) (integrable_const (μ:=(p j : Measure ℝ)) (1:ℝ))
              (fun z => ((g j).2.2 (x-z)).2)

def Prefix.supports (H : ℝ→ℝ→ℝ) (err : ℝ) : Prefix→Prop
  | .cutoff s f _ => ∀ x, f x≤H s x+err
  | .choose s _ p child => ∀ j, (child j).supports H err ∧
      ∀ x, PacketQuadrature.avg (p j) (H (child j).clock) x≤H s x

/-- A pointwise terminal envelope with a single additive error propagates
through every adapted choice. The error is paid once, regardless of path
length. Continuous action observations use their full probability laws. -/
theorem prefixBarrier (H : ℝ→ℝ→ℝ) (good : ∀ s, PacketQuadrature.Good (H s))
    (err : ℝ) (G : Prefix) (supports : G.supports H err) :
    ∀ x, G.value.1 x≤H G.clock x+err := by
  induction G with
  | cutoff s f g => exact supports
  | choose s n p child ih =>
    intro x
    change Finset.univ.sup' Finset.univ_nonempty
      (fun j => PacketQuadrature.avg (p j) (child j).value.1 x)≤H s x+err
    apply Finset.sup'_le
    intro j _
    have intH := translateIntegrable (p j) (good (child j).clock) x
    have comp := integral_mono (translateIntegrable (p j) (child j).value.2 x)
      (intH.add (integrable_const err)) (fun z => ih j (supports j).1 (x-z))
    simp only [Pi.add_apply,integral_add intH (integrable_const err),integral_const,
      probReal_univ,one_smul] at comp
    exact comp.trans (add_le_add ((supports j).2 x) (le_refl err))

#print axioms prefixBarrier

#print axioms dyadicSecond
#print axioms compactKernel
#print axioms assemble
end QueryDiscount.WidthModulus
