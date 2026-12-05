import QueryPlantRare
namespace QueryDiscount.Plant
open Finset Filter
open scoped BigOperators Topology
def poly (n : ℕ) : ℝ := 64*((n:ℝ)+1)^2
theorem finite_rarity {δ : ℝ} (dp : 0<δ) (ds : δ<1) {t : ℝ} (tp : 0≤t) (n) :
    let E := 1-bestSuccess (prior (smooth δ) (fun x => (smooth_pos dp ds x).le)) t n
    E≤poly n*δ*Cert.Ew model t n ∧ δ*(1-δ)^n*Cert.Ew model t n≤poly n*E := by
  intro E
  let W := Cert.Ew model t n
  let U := tail n ⌊t*n⌋₊
  have wu : W≤U := plant_upper n _
  have wn : 0≤W := (Cert.err_bounds _ _).1
  have un := wn.trans wu
  have en : 0≤E := by
    have := (Cert.sandwich (prior (smooth δ) (fun x => (smooth_pos dp ds x).le)) (m:=0) le_rfl (fun x => (smooth_pos dp ds x).le) (smooth_norm δ) tp n).1
    simpa [E] using this
  have polynomial : ((1+2*n:ℕ):ℝ)*n≤poly n := by unfold poly;push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
  have widen : 16*((2*(1+2*n):ℕ):ℝ)≤poly n := by unfold poly;push_cast;nlinarith [Nat.cast_nonneg (α:=ℝ) n,sq_nonneg (n:ℝ)]
  have sum := one_add_mul_le_pow (a:=-(7*δ/16)) (by linarith : -(2:ℝ) ≤ -(7*δ/16)) n
  have mass : 1-(1-7*δ/16)^n≤(n:ℝ)*δ := by
    rw [←sub_eq_add_neg] at sum;nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) dp.le]
  constructor
  · have u := (smooth_upper dp ds tp n).trans (mul_le_mul_of_nonneg_right mass un)
    have h := u.trans (mul_le_mul_of_nonneg_left (plant_lower n ⌊t*n⌋₊) (mul_nonneg (Nat.cast_nonneg _) dp.le))
    calc
      E ≤ _ := h
      _ = (((1+2*n:ℕ):ℝ)*n)*(δ*W) := by change _*(_*W)=_;ring
      _ ≤ poly n*(δ*W) := mul_le_mul_of_nonneg_right polynomial (mul_nonneg dp.le wn)
      _ = _ := by ring
  · have le := (mul_le_mul_of_nonneg_left wu (by positivity [sub_pos.mpr ds] : 0≤δ/16*(1-δ)^n)).trans (smooth_finite dp ds tp n)
    have big := mul_le_mul_of_nonneg_right widen en
    change δ*(1-δ)^n*W≤_
    change δ/16*(1-δ)^n*W≤_*E at le
    nlinarith
theorem poly_rate : Tendsto (fun n : ℕ => Real.log (poly n)/n) atTop (𝓝 0) := by
  have shift : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have g : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp shift
  have eq (n : ℕ) : Real.log (poly n)/n=Real.log 64/n+2*(Real.log ((n:ℝ)+1)/n) := by
    rw [poly,Real.log_mul (by norm_num) (by positivity),Real.log_pow,add_div];ring
  simpa only [eq,mul_zero,add_zero] using (tendsto_const_div_atTop_nhds_zero_nat (Real.log 64)).add (g.const_mul 2)
theorem price_of_rarity {t γ : ℝ} (lo : 3≤t) (hi : t<4) (δ : ℕ→ℝ) (dp : ∀n,0<δ n) (ds : ∀n,δ n<1)
    (rarely : Tendsto δ atTop (𝓝 0)) (speed : Tendsto (fun n : ℕ => -Real.log (δ n)/n) atTop (𝓝 γ)) :
    Tendsto (fun n : ℕ => -Real.log (1-bestSuccess (prior (smooth (δ n))
      (fun x => (smooth_pos (dp n) (ds n) x).le)) t n)/n) atTop (𝓝 (entropy ((t-2)/(4-t))+γ)) := by
  let E (n : ℕ) := 1-bestSuccess (prior (smooth (δ n)) (fun x => (smooth_pos (dp n) (ds n) x).le)) t n
  let W := Cert.Ew model t
  let q := (t-2)/(4-t)
  have wlim := (all_mid_rates lo hi).1
  have tp : 0≤t := by linarith
  obtain ⟨q1,eq,_⟩ := parameters lo hi
  have wpos : ∀ᶠ n : ℕ in atTop,0<W n := by
    simpa only [W,eq] using positive_eventual (zero_lt_one.trans_le q1)
  have al : Tendsto (fun n : ℕ => Real.log (1-δ n)) atTop (𝓝 0) := by
    have d := (tendsto_const_nhds (x:=(1:ℝ)) (f:=atTop (α:=ℕ))).sub rarely
    simpa [Function.comp_def] using (Real.continuousAt_log (by norm_num : (1:ℝ)-0≠0)).tendsto.comp d
  have lower := (wlim.add speed).sub poly_rate
  have upper := ((wlim.add speed).add poly_rate).sub al
  simp only [sub_zero,add_zero] at lower upper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower upper
  all_goals
    filter_upwards [wpos,eventually_gt_atTop 0] with n wp np
    have ep := (finite_rarity (dp n) (ds n) tp n).2
    have en : 0<E n := (mul_pos_iff_of_pos_left (by unfold poly;positivity : 0<poly n)).mp ((mul_pos (mul_pos (dp n) (pow_pos (sub_pos.mpr (ds n)) _)) wp).trans_le ep)
    have nr := (Nat.cast_pos (α:=ℝ)).mpr np
  · have le := Real.log_le_log en (finite_rarity (dp n) (ds n) tp n).1
    rw [Real.log_mul ((mul_pos (by unfold poly;positivity) (dp n)).ne' : poly n*δ n≠0) wp.ne',Real.log_mul (by unfold poly;positivity) (dp n).ne'] at le
    change -Real.log (W n)/n+ -Real.log (δ n)/n-Real.log (poly n)/n≤ -Real.log (E n)/n
    rw [←add_div,←sub_div];exact div_le_div_of_nonneg_right (by linarith) nr.le
  · have le := Real.log_le_log (mul_pos (mul_pos (dp n) (pow_pos (sub_pos.mpr (ds n)) _)) wp) ep
    rw [Real.log_mul (mul_pos (dp n) (pow_pos (sub_pos.mpr (ds n)) _)).ne' wp.ne',Real.log_mul (dp n).ne' (pow_pos (sub_pos.mpr (ds n)) _).ne',
      Real.log_pow,Real.log_mul (by unfold poly;positivity) en.ne'] at le
    change -Real.log (E n)/n ≤ -Real.log (W n)/n+ -Real.log (δ n)/n+Real.log (poly n)/n-Real.log (1-δ n)
    rw [←add_div,←add_div];apply (div_le_iff₀ nr).mpr;rw [sub_mul,div_mul_cancel₀ _ nr.ne'];linarith
#print axioms price_of_rarity
end QueryDiscount.Plant
