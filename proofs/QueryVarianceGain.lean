import QueryVarianceClock

namespace QueryDiscount.VarianceGain
open Filter MeasureTheory
open scoped Topology

/-- Leading conditional term of the serial Gaussian PDE at a physical probe. -/
theorem timeBound {a b d v curvature : ℝ} (low : a*d≤v) (high : v≤b*d) (nonneg : 0≤d) :
    v*curvature≤d*max (a*curvature) (b*curvature) := by
  by_cases positive : 0≤curvature
  · exact (mul_le_mul_of_nonneg_right high positive).trans
      ((by ring : b*d*curvature=d*(b*curvature)).le.trans (mul_le_mul_of_nonneg_left (le_max_right ..) nonneg))
  · exact (mul_le_mul_of_nonpos_right low (le_of_not_ge positive)).trans
      ((by ring : a*d*curvature=d*(a*curvature)).le.trans (mul_le_mul_of_nonneg_left (le_max_left ..) nonneg))

noncomputable def scale (root localVariance p α : ℝ) :=
  Real.sqrt ((1-α)*root^2+α*p*localVariance)

noncomputable def skew (l h : ℝ) := h/(h+l)

theorem identity {l h L H p α : ℝ} (lp : 0<l) (hp : 0<h) (lz : 0≤L) (hz : 0≤H)
    (pp : 0≤p) (az : 0≤α) (aa : α<1) :
    skew (scale l L p α) (scale h H p α)-skew l h =
    α*p*(H*l^2-L*h^2)/((scale h H p α*l+h*scale l L p α)*(scale h H p α+scale l L p α)*(h+l)) := by
  let u := scale l L p α
  let v := scale h H p α
  have up : 0<u := Real.sqrt_pos.mpr (by positivity [sub_pos.mpr aa])
  have vp : 0<v := Real.sqrt_pos.mpr (by positivity [sub_pos.mpr aa])
  have us : u^2=(1-α)*l^2+α*p*L := Real.sq_sqrt (by positivity [sub_pos.mpr aa])
  have vs : v^2=(1-α)*h^2+α*p*H := Real.sq_sqrt (by positivity [sub_pos.mpr aa])
  change v/(v+u)-h/(h+l)=α*p*(H*l^2-L*h^2)/((v*l+h*u)*(v+u)*(h+l))
  have dif : (v*l)^2-(h*u)^2=α*p*(H*l^2-L*h^2) := by
    rw [mul_pow,mul_pow,us,vs];ring
  rw [←dif]
  field_simp
  ring

/-- The linear gain from any violating reachable residual dominates every
fixed cubic-order perturbation of its centered Gaussian payoff. -/
theorem dominates {l h L H p : ℝ} (lp : 0<l) (hp : 0<h) (lz : 0≤L) (hz : 0≤H)
    (pp : 0<p) (gap : L*h^2<H*l^2) (C : ℝ) :
    ∀ᶠ α : ℝ in 𝓝[>] 0, skew l h+C*α*Real.sqrt α < skew (scale l L p α) (scale h H p α) := by
  let den := fun α => (scale h H p α*l+h*scale l L p α)*(scale h H p α+scale l L p α)*(h+l)
  have dp : 0<den 0 := by simp [den,scale,Real.sqrt_sq hp.le,Real.sqrt_sq lp.le];positivity
  have cont : Continuous den := by dsimp [den,scale];fun_prop
  have take : Tendsto (fun α : ℝ => C*Real.sqrt α*den α) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun α : ℝ => C*Real.sqrt α*den α) := by fun_prop
    simpa using (hc.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  have nd : ∀ᶠ α : ℝ in 𝓝[>] 0,0<den α := (cont.continuousAt.continuousWithinAt (s:=Set.Ioi 0)).eventually_const_lt dp
  have one : ∀ᶠ α : ℝ in 𝓝[>] 0,α<1 := mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  filter_upwards [take.eventually_lt_const (mul_pos pp (sub_pos.mpr gap)),nd,one,self_mem_nhdsWithin] with α small positive aa ap
  have az : 0<α := ap
  have eq := identity lp hp lz hz pp.le az.le aa
  change _=α*p*(H*l^2-L*h^2)/den α at eq
  have bound : C*Real.sqrt α<p*(H*l^2-L*h^2)/den α := (lt_div_iff₀ positive).mpr small
  have right := mul_lt_mul_of_pos_left bound az
  rw [←mul_div_assoc] at right
  rw [mul_assoc α p] at eq
  rw [←eq] at right
  nlinarith only [right] 

#print axioms timeBound
#print axioms identity
#print axioms dominates
end QueryDiscount.VarianceGain
