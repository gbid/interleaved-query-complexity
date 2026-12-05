import QueryPlantSmooth
namespace QueryDiscount.Plant
open Finset Filter
open scoped BigOperators Topology
theorem approximating_iid {q ε : ℝ} (qp : 0<q) (ep : 0<ε) :
    ∃ (p : X→ℝ) (pp : ∀x,0<p x),(∑x,p x)=1 ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-(entropy q+ε)*n)≤1-bestSuccess (prior p (fun x => (pp x).le)) (duration q) n := by
  let δ := 1-Real.exp (-ε/3)
  have dp : 0<δ := by dsimp [δ];have := Real.exp_lt_one_iff.mpr (by linarith : -ε/3<0);linarith
  have ds : δ<1 := by dsimp [δ];linarith [Real.exp_pos (-ε/3)]
  let c := δ/32
  have cp : 0<c := by dsimp [c];positivity
  have tp : 0≤duration q := by unfold duration;positivity
  refine ⟨smooth δ,smooth_pos dp ds,smooth_norm δ,?_⟩
  have lim := log_cost.sub (tendsto_const_div_atTop_nhds_zero_nat (Real.log c))
  simp only [sub_zero] at lim
  have small := lim.eventually_lt_const (show 0<ε/3 by linarith)
  filter_upwards [tail_lower qp (by linarith : entropy q<entropy q+ε/3),small,eventually_gt_atTop 0] with n tail vanish np
  let E := 1-bestSuccess (prior (smooth δ) (fun x => (smooth_pos dp ds x).le)) (duration q) n
  have upper := smooth_finite dp ds tp n
  have prod := (mul_le_mul_of_nonneg_left tail (show 0≤δ/16*(1-δ)^n from by positivity [sub_pos.mpr ds])).trans upper
  have nr := (Nat.cast_pos (α:=ℝ)).mpr np
  have eq : δ/16*(1-δ)^n*((1/2:ℝ)*Real.exp (-(entropy q+ε/3)*n))=c*Real.exp (-(entropy q+2*ε/3)*n) := by
    rw [show 1-δ=Real.exp (-ε/3) by dsimp [δ];ring,←Real.exp_nat_mul]
    dsimp [c];rw [show n*(-ε/3)=(-ε/3)*n by ring]
    rw [show -(entropy q+2*ε/3)*n=(-ε/3)*n+(-(entropy q+ε/3)*n) by ring,Real.exp_add];ring
  rw [eq] at prod
  change _≤((2*(1+2*n):ℕ):ℝ)*E at prod
  have ene : 0<E := (mul_pos_iff_of_pos_left (by positivity : 0<((2*(1+2*n):ℕ):ℝ))).mp ((mul_pos cp (Real.exp_pos _)).trans_le prod)
  have ext : c*Real.exp (-(entropy q+2*ε/3)*n)≤(4*((n:ℝ)+1))*E := by push_cast at prod;nlinarith [ene]
  have L := Real.log_le_log (mul_pos cp (Real.exp_pos _)) ext
  rw [Real.log_mul cp.ne' (Real.exp_pos _).ne',Real.log_exp,Real.log_mul (by positivity) ene.ne'] at L
  change Real.log (4*((n:ℝ)+1))/n-Real.log c/n<ε/3 at vanish
  rw [←sub_div] at vanish
  have van := (div_lt_iff₀ nr).mp vanish
  apply (Real.exp_le_exp.mpr (show -(entropy q+ε)*n≤Real.log E by nlinarith)).trans_eq (Real.exp_log ene)
noncomputable def rare (n : ℕ) := 1/(2*((n:ℝ)+1))
theorem rare_pos (n : ℕ) : 0<rare n := by unfold rare;positivity
theorem rare_lt (n : ℕ) : rare n<1 := by unfold rare;rw [div_lt_one (by positivity)];linarith [Nat.cast_nonneg (α:=ℝ) n]
theorem varying_prior (n) {t : ℝ} (tp : 0≤t) :
    Cert.Ew model t n≤256*((n:ℝ)+1)^2*(1-bestSuccess (prior (smooth (rare n))
      (fun x => (smooth_pos (rare_pos n) (rare_lt n) x).le)) t n) := by
  let δ := rare n
  let E := 1-bestSuccess (prior (smooth δ) (fun x => (smooth_pos (rare_pos n) (rare_lt n) x).le)) t n
  have dp := rare_pos n
  have ds := rare_lt n
  have bern := one_add_mul_le_pow (a:=-δ) (by linarith : -(2:ℝ)≤ -δ) n
  have N : 0<(n:ℝ)+1 := by positivity
  have nd : (n:ℝ)*δ≤1/2 := by dsimp [δ,rare];field_simp;linarith
  have half : (1/2:ℝ)≤(1-δ)^n := by simpa only [←sub_eq_add_neg] using (show (1/2:ℝ)≤(1+ -δ)^n from (by linarith : (1/2:ℝ)≤1+(n:ℝ)* -δ).trans bern)
  have U := smooth_finite dp ds tp n
  change δ/16*(1-δ)^n*tail n ⌊t*n⌋₊≤((2*(1+2*n):ℕ):ℝ)*E at U
  have lp := plant_upper n ⌊t*n⌋₊
  change Cert.Ew model t n≤_ at lp
  have tz := (Cert.err_bounds _ _).1.trans lp
  have h := (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left half (div_nonneg dp.le (by norm_num))) tz).trans U
  have factor : δ/16*(1/2)=1/(64*((n:ℝ)+1)) := by dsimp [δ,rare];field_simp;ring
  rw [factor,one_div,←div_eq_inv_mul] at h
  have g := (div_le_iff₀ (by positivity)).mp h
  have non : 0≤E := by
    have z := (Cert.sandwich (prior (smooth δ) (fun x => (smooth_pos dp ds x).le)) (m:=0) le_rfl (fun x => (smooth_pos dp ds x).le) (smooth_norm δ) tp n).1
    simpa [E] using z
  apply lp.trans (g.trans _);push_cast
  nlinarith [mul_nonneg non (show 0≤(n:ℝ)+1 by positivity)]
#print axioms approximating_iid
#print axioms varying_prior
end QueryDiscount.Plant
