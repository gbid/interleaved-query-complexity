import QueryPlantBinomial
namespace QueryDiscount.Plant
open Finset Filter
open scoped BigOperators Topology
theorem tail_upper {q : ℝ} (q1 : 1≤q) (n) : tail n ⌊duration q*n⌋₊≤(base q)^n := by
  let t := duration q
  let s := Real.log q
  have qp : 0<q := zero_lt_one.trans_le q1
  have tp : 0≤t := by unfold t duration;positivity
  have h := independent_tail n (fun _ => (univ:Finset R)) (fun _ _ => (1/8:ℝ))
    (fun _ r => (template r:ℝ)) (fun _ _ => by norm_num) t (Real.log_nonneg q1) (ρ:=base q)
    (fun _ => by
      change ∑r,(1/8:ℝ)*Real.exp (s*((template r:ℝ)-t))≤Real.exp (-s*t)*hardMoment s
      simp_rw [mul_sub,Real.exp_sub];unfold hardMoment
      rw [←mul_sum,←sum_div];rw [show -s*t= -(s*t) by ring,Real.exp_neg];ring_nf;exact le_rfl)
  rw [←template_tail, fair,sum_div]
  simp only [Fintype.piFinset_univ] at h
  apply le_trans _ h;apply sum_le_sum;intro w _
  have eq : ⌊duration q*n⌋₊<∑i,template (w i) ↔ t*n<∑i,(template (w i):ℝ) := by
    rw [←Nat.cast_sum,Nat.floor_lt (mul_nonneg tp (Nat.cast_nonneg _))]
  by_cases f : ⌊duration q*n⌋₊<∑i,template (w i) <;> simp [f,eq.mp,show (t*n<∑i,(template (w i):ℝ)) ↔ _ from eq.symm,R]
theorem positive_eventual {q : ℝ} (qp : 0<q) :
    ∀ᶠ n : ℕ in atTop,0<Cert.Ew model (duration q) n := by
  filter_upwards [tail_lower qp (by linarith : entropy q<entropy q+1)] with n h
  have b := h.trans (plant_lower n _)
  have pos : 0<(1/2:ℝ)*Real.exp (-(entropy q+1)*n) := by positivity
  have h' := (mul_pos_iff_of_pos_left (by positivity : 0<((1+2*n:ℕ):ℝ))).mp (pos.trans_le b)
  exact h'
theorem log_cost : Tendsto (fun n : ℕ => Real.log (4*((n:ℝ)+1))/n) atTop (𝓝 0) := by
  have shift : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  have negligible : Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1)/n) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp shift
  have const := tendsto_const_div_atTop_nhds_zero_nat (Real.log 4)
  have eq (n : ℕ) : Real.log (4*((n:ℝ)+1))/n=Real.log 4/n+Real.log ((n:ℝ)+1)/n := by
    rw [Real.log_mul (by norm_num) (by positivity),add_div]
  simpa only [eq,zero_add] using const.add negligible

theorem worst_limit {q : ℝ} (q1 : 1≤q) :
    Tendsto (fun n : ℕ => -Real.log (Cert.Ew model (duration q) n)/n) atTop (𝓝 (entropy q)) := by
  let E := Cert.Ew model (duration q)
  have qp := zero_lt_one.trans_le q1
  have bp := base_pos qp
  have hi (n) : E n≤(base q)^n := (plant_upper n _).trans (tail_upper q1 n)
  rw [tendsto_order]
  constructor
  · intro l lt
    filter_upwards [positive_eventual qp,eventually_gt_atTop 0] with n pos np
    apply lt_of_lt_of_le lt
    have le := Real.log_le_log pos (hi n);rw [Real.log_pow] at le
    rw [entropy_base qp];apply (le_div_iff₀ (Nat.cast_pos.mpr np)).mpr;linarith
  · intro l lt
    let K := (entropy q+l)/2
    have above : entropy q<K := by dsimp [K];linarith
    have less : K<l := by dsimp [K];linarith
    have small := log_cost.eventually_lt_const (show 0<l-K by linarith)
    filter_upwards [tail_lower qp above,small,positive_eventual qp,eventually_gt_atTop 0] with n lo vanish pos np
    have nr := (Nat.cast_pos (α:=ℝ)).mpr np
    have h := lo.trans (plant_lower n _)
    change (1/2:ℝ)*Real.exp (-K*n)≤((1+2*n:ℕ):ℝ)*E n at h
    have bigger : Real.exp (-K*n)≤(4*((n:ℝ)+1))*E n := by push_cast at h;nlinarith [show 0≤E n from pos.le]
    have log := Real.log_le_log (Real.exp_pos _) bigger
    rw [Real.log_exp,Real.log_mul (by positivity) pos.ne'] at log
    apply (div_lt_iff₀ nr).mpr;have v := (div_lt_iff₀ nr).mp vanish
    linarith
theorem nonattainment {q : ℝ} (q1 : 1<q) (p : X→ℝ) (nn : ∀x,0≤p x) (norm : ∑x,p x=1) :
    Tendsto (fun n : ℕ => -Real.log (Cert.Ew model (duration q) n)/n) atTop (𝓝 (entropy q)) ∧
    ∃ρ : ℝ,0≤ρ ∧ ρ<Real.exp (-entropy q) ∧ ∀n,1-bestSuccess (prior p nn) (duration q) n≤ρ^n := by
  have qp := zero_lt_one.trans q1
  have tp : 0≤duration q := by unfold duration;positivity
  have base_id : Real.exp (-entropy q)=base q := by rw [entropy_base qp,neg_neg,Real.exp_log (base_pos qp)]
  refine ⟨worst_limit q1.le,?_⟩
  rw [base_id]
  by_cases out : ∃x,0<p x ∧ critical x=false
  · exact iid_strict_price p nn norm out tp (Real.log_pos q1)
  · have face (x) (xp : 0<p x) : critical x=true := by cases h : critical x;exact False.elim (out ⟨x,xp,h⟩);rfl
    exact ⟨0,le_rfl,base_pos qp,fun n => by rw [iid_face p nn norm face tp n,sub_self];positivity⟩
#print axioms worst_limit
#print axioms nonattainment
end QueryDiscount.Plant
