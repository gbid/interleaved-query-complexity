import QueryReliability
namespace QueryDiscount.Cert
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z]
theorem price_mono (M : Model X Q Z) {s t : ℝ} (le : s≤t) (n) : curve M t n≤curve M s n :=
  antitone M _ (Nat.floor_mono (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg n)))
theorem ordered_convex (M : Model X Q Z) (norm : ∑x,M.mass x=1) {s t w : ℝ}
    (sp : 0≤s) (st : s≤t) (ok : 0<curve M t 1) (wp : 0<w) (ws : w<1) :
    rate M (w*s+(1-w)*t)≤w*rate M s+(1-w)*rate M t := by
  let u := w*s+(1-w)*t
  have up : 0≤u := add_nonneg (mul_nonneg wp.le sp) (mul_nonneg (by linarith) (sp.trans st))
  have ut : u≤t := by dsimp [u];nlinarith [mul_nonneg wp.le (sub_nonneg.mpr st)]
  have sk := ok.trans_le (price_mono M st 1)
  have uk := ok.trans_le (price_mono M ut 1)
  let A (n : ℕ) := ⌊w*n⌋₊
  let B (n : ℕ) := n-A n
  have aReal (n : ℕ) : (A n:ℝ)≤w*n := Nat.floor_le (by positivity)
  have an (n : ℕ) : A n≤n := by
    exact_mod_cast (aReal n).trans (mul_le_of_le_one_left (Nat.cast_nonneg n) ws.le)
  have br (n : ℕ) : (B n:ℝ)=n-(A n:ℝ) := Nat.cast_sub (an n)
  have wt : Tendsto (fun n : ℕ => w*n) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop wp
  have atends : Tendsto A atTop atTop := tendsto_nat_floor_atTop.comp wt
  have btends : Tendsto B atTop atTop := by
    apply tendsto_atTop_mono (f:=fun n : ℕ => ⌊(1-w)*n⌋₊)
    · intro n;apply (Nat.cast_le (α:=ℝ)).mp;rw [br]
      have h := Nat.floor_le (by positivity [sub_pos.mpr ws] : 0≤(1-w)*n)
      linarith [aReal n]
    · exact tendsto_nat_floor_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr ws))
  have aratio : Tendsto (fun n : ℕ => (A n:ℝ)/n) atTop (𝓝 w) := by
    have h := (tendsto_nat_floor_div_atTop.comp wt).mul_const w
    simp only [one_mul] at h
    apply h.congr';filter_upwards [eventually_gt_atTop 0] with n hn
    change (A n:ℝ)/(w*n)*w=A n/n;field_simp [wp.ne',(Nat.cast_pos (α:=ℝ)).mpr hn|>.ne']
  have bratio : Tendsto (fun n : ℕ => (B n:ℝ)/n) atTop (𝓝 (1-w)) := by
    have h := (tendsto_const_nhds (x:=(1:ℝ))).sub aratio
    apply h.congr';filter_upwards [eventually_gt_atTop 0] with n hn
    change 1-(A n:ℝ)/n=B n/n;rw [br];field_simp [(Nat.cast_pos (α:=ℝ)).mpr hn|>.ne']
  have cap (n : ℕ) : ⌊u*n⌋₊≤⌊s*(A n)⌋₊+⌊t*(B n)⌋₊+1 := by
    apply Nat.le_of_lt_succ;rw [Nat.floor_lt (by positivity)]
    push_cast
    have mix : u*n≤s*(A n)+t*(B n) := by
      rw [br];dsimp [u];nlinarith [mul_nonneg (sub_nonneg.mpr st) (sub_nonneg.mpr (aReal n))]
    linarith [Nat.lt_floor_add_one (s*(A n)),Nat.lt_floor_add_one (t*(B n))]
  have L := cert_limit M norm up uk
  have R := (aratio.mul ((cert_limit M norm sp sk).comp atends)).add
    (bratio.mul ((cert_limit M norm (sp.trans st) ok).comp btends))
  apply le_of_tendsto_of_tendsto L R
  filter_upwards [atends.eventually_gt_atTop 0,btends.eventually_gt_atTop 0,eventually_gt_atTop 0] with n ha hb hn
  have p := positive M sp sk (A n) ha
  have q := positive M (sp.trans st) ok (B n) hb
  have cross' := cross M (A n) (B n) ⌊s*(A n)⌋₊ ⌊t*(B n)⌋₊
  have ab : A n+B n=n := Nat.add_sub_of_le (an n)
  rw [ab] at cross'
  have both : curve M s (A n)*curve M t (B n)≤curve M u n := cross'.trans (antitone M _ (cap n))
  have logs := Real.log_le_log (mul_pos p q) both
  rw [Real.log_mul p.ne' q.ne'] at logs
  change -Real.log (curve M u n)/n≤((A n:ℝ)/n)*(-Real.log (curve M s (A n))/(A n))+
    ((B n:ℝ)/n)*(-Real.log (curve M t (B n))/(B n))
  have a := (Nat.cast_pos (α:=ℝ)).mpr ha
  have b := (Nat.cast_pos (α:=ℝ)).mpr hb
  have nr := (Nat.cast_pos (α:=ℝ)).mpr hn
  field_simp [a.ne',b.ne',nr.ne'];nlinarith [mul_nonneg (mul_nonneg a.le b.le) (sub_nonneg.mpr logs)]
#print axioms ordered_convex
end QueryDiscount.Cert
