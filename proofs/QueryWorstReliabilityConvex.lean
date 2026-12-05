import QueryReliabilitySharedPrior
namespace QueryDiscount.Cert
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
theorem worst_convex (M : Model X Q Z) {s t w : ℝ} (sp : 0≤s) (st : s≤t)
    (one : 0<Ew M t 1) (wp : 0<w) (ws : w<1) :
    worstRate M (w*s+(1-w)*t)≤w*worstRate M s+(1-w)*worstRate M t := by
  let u := w*s+(1-w)*t
  have up : 0≤u := add_nonneg (mul_nonneg wp.le sp) (mul_nonneg (by linarith) (sp.trans st))
  have ut : u≤t := by dsimp [u];nlinarith [mul_nonneg wp.le (sub_nonneg.mpr st)]
  have ok := one.trans_le (worst_price M ut 1)
  have so := one.trans_le (worst_price M st 1)
  have lim := (((worst_failure_limit M sp so).const_mul w).add ((worst_failure_limit M (sp.trans st) one).const_mul (1-w))).add
    (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4))
  simp only [add_zero] at lim
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [eventually_gt_atTop 0] with r rp
  have rr := Nat.cast_pos (α:=ℝ).mpr rp
  let R := copies M (Fin r)
  obtain ⟨p,pp,pn,lb,hb⟩ := hard_pair R ⌊s*r⌋₊ ⌊t*r⌋₊
  let U := reweight R p (fun x => (pp x).le)
  have low : Ew M s r/4≤curve U (s*r) 1 := by simpa [Ew,curve,U] using lb
  have high : Ew M t r/4≤curve U (t*r) 1 := by simpa [Ew,curve,U] using hb
  have es := worst_positive M sp so rp
  have et := worst_positive M (sp.trans st) one rp
  have op := (div_pos et (by norm_num : (0:ℝ)<4)).trans_le high
  have mid := block_shadow M rp p pp pn up ok (op.trans_le (price_mono U (mul_le_mul_of_nonneg_right ut rr.le) 1))
  have cv := ordered_convex U pn (mul_nonneg sp rr.le) (mul_le_mul_of_nonneg_right st rr.le) op wp ws
  have re : u*r=w*(s*r)+(1-w)*(t*r) := by dsimp [u];ring
  change (r:ℝ)*worstRate M u≤rate U (u*r) at mid
  rw [re] at mid
  have L := Real.log_le_log (div_pos es (by norm_num : (0:ℝ)<4)) low
  have H := Real.log_le_log (div_pos et (by norm_num : (0:ℝ)<4)) high
  rw [Real.log_div es.ne' (by norm_num)] at L
  rw [Real.log_div et.ne' (by norm_num)] at H
  have slo := (single_rate U pn (s*r)).trans (neg_le_neg L)
  have shi := (single_rate U pn (t*r)).trans (neg_le_neg H)
  have sum := add_le_add (mul_le_mul_of_nonneg_left slo wp.le) (mul_le_mul_of_nonneg_left shi (sub_nonneg.mpr ws.le))
  have comb := mid.trans (cv.trans sum)
  change worstRate M u≤w*(-Real.log (Ew M s r)/r)+(1-w)*(-Real.log (Ew M t r)/r)+Real.log 4/r
  rw [show w*(-Real.log (Ew M s r)/r)+(1-w)*(-Real.log (Ew M t r)/r)+Real.log 4/r=
    (w*(-(Real.log (Ew M s r)-Real.log 4))+(1-w)*(-(Real.log (Ew M t r)-Real.log 4)))/r by ring]
  exact (le_div_iff₀ rr).mpr (by simpa only [mul_comm (worstRate M u)] using comb)
#print axioms worst_convex

theorem block_iid_witness (M : Model X Q Z) {t ε : ℝ} (tp : 0≤t)
    (one : 0<Ew M t 1) (ep : 0<ε) :
    ∀ᶠ r : ℕ in atTop, ∃ (p : (Fin r→X)→ℝ) (pp : ∀x,0<p x),
      (∑x,p x)=1 ∧ let U := reweight (copies M (Fin r)) p (fun x => (pp x).le)
      0<curve U (t*r) 1 ∧ worstRate M t≤rate U (t*r)/r ∧
        rate U (t*r)/r<worstRate M t+ε := by
  have lim := (worst_failure_limit M tp one).add (tendsto_const_div_atTop_nhds_zero_nat (Real.log 4))
  simp only [add_zero] at lim
  have near := lim.eventually_lt_const (show worstRate M t<worstRate M t+ε by linarith)
  filter_upwards [near,eventually_gt_atTop 0] with r close rp
  have rr := Nat.cast_pos (α:=ℝ).mpr rp
  obtain ⟨p,pp,pn,lb,_⟩ := hard_pair (copies M (Fin r)) ⌊t*r⌋₊ ⌊t*r⌋₊
  let U := reweight (copies M (Fin r)) p (fun x => (pp x).le)
  have low : Ew M t r/4≤curve U (t*r) 1 := by simpa [Ew,curve,U] using lb
  have er := worst_positive M tp one rp
  have pos := (div_pos er (by norm_num : (0:ℝ)<4)).trans_le low
  have left := block_shadow M rp p pp pn tp one pos
  have L := Real.log_le_log (div_pos er (by norm_num : (0:ℝ)<4)) low
  rw [Real.log_div er.ne' (by norm_num)] at L
  have hi := div_le_div_of_nonneg_right ((single_rate U pn (t*r)).trans (neg_le_neg L)) rr.le
  refine ⟨p,pp,pn,pos,(le_div_iff₀ rr).mpr (by simpa only [mul_comm (worstRate M t)] using left),hi.trans_lt ?_⟩
  change -Real.log (Ew M t r)/r+Real.log 4/r<worstRate M t+ε at close
  linarith only [close,show -(Real.log (Ew M t r)-Real.log 4)/(r:ℝ)=
    -Real.log (Ew M t r)/r+Real.log 4/r by ring]
#print axioms block_iid_witness
end QueryDiscount.Cert
