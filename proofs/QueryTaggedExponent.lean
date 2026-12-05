import QueryTaggedProgram
import QuerySequentialFailure
import QueryFailurePrior
namespace QueryDiscount.Tagged
noncomputable section
open Finset Filter
open scoped BigOperators Topology

def tiltCategory (p : ℝ) : Fin 3→ℝ := ![1-p,p/2,p/2]
def kl (p : ℝ) := ∑i,tiltCategory p i*Real.log (tiltCategory p i/base i)
theorem kl_at : kl (2/3)=Real.log (7/4) := by
  have lg : Real.log (7/16)+Real.log (7/4)+Real.log 7=3*Real.log (7/4) := by
    rw [←Real.log_mul (by norm_num) (by norm_num),←Real.log_mul (by norm_num) (by norm_num),
      show (7/16:ℝ)*(7/4)*7=(7/4)^3 by norm_num,Real.log_pow];norm_num
  norm_num [kl,Fin.sum_univ_succ,tiltCategory,base] at *;linarith
theorem kl_near {K : ℝ} (above : Real.log (7/4)<K) :
    ∃ p : ℝ,2/3<p ∧ p<1 ∧ kl p<K := by
  have cont : ContinuousAt kl (2/3) := by
    change ContinuousAt (fun p => ∑ i,tiltCategory p i*Real.log (tiltCategory p i/base i)) _
    simp [Fin.sum_univ_succ,tiltCategory,base];fun_prop (disch := norm_num)
  have ev := cont.tendsto.eventually_lt_const (kl_at ▸ above)
  have below : ∀ᶠ p in 𝓝[>] (2/3:ℝ),p<1 := (eventually_lt_nhds (by norm_num : (2/3:ℝ)<1)).filter_mono nhdsWithin_le_nhds
  obtain ⟨p,h,b,l⟩ := ((show ∀ᶠ p in 𝓝[>] (2/3:ℝ),2/3<p from self_mem_nhdsWithin).and
    (below.and (ev.filter_mono nhdsWithin_le_nhds))).exists
  exact ⟨p,h,b,l⟩

theorem full_lower {K : ℝ} (above : Real.log (7/4)<K) :
    ∃ ρ σ : ℝ,0≤ρ ∧ ρ<1 ∧ 0≤σ ∧ σ<1 ∧ ∀ n : ℕ,
      (1-ρ^n-σ^n)*Real.exp (-K*n)≤1-bestSuccess model (7/3) n := by
  obtain ⟨p,low,hi,hkl⟩ := kl_near above
  let v := tiltCategory p
  let u := law v
  have pos (i : Fin 3) : 0<v i := by fin_cases i <;> simp [v,tiltCategory] <;> linarith
  have up (x : Input) : 0<u x := mul_pos (pos _) (within_pos _)
  have un : ∑x,u x=1 := by
    have e := law_sum v (fun _ => 1)
    simp [Fin.sum_univ_succ,v,tiltCategory] at e;exact e
  have en : (∑ x,u x*Real.log (u x/model.mass x))<K := by
    have eq (x) : u x/model.mass x=v (cat x)/base (cat x) := by
      change (v (cat x)*within x)/(base (cat x)*within x)=_
      field_simp [(within_pos x).ne',(base_pos _).ne']
    simp_rw [eq];rw [show (∑ x,u x*Real.log (v (cat x)/base (cat x)))=_ from law_sum v (fun i => Real.log (v i/base i))]
    exact hkl
  have ec (r : Bool) : (∑x,u x*(cost r x:ℝ))=2*p := by
    rw [show (∑ x,u x*(cost r x:ℝ))=_ from law_sum v (fun i => (fees r i:ℝ))]
    cases r <;> simp [Fin.sum_univ_succ,v,tiltCategory,fees] <;> ring
  apply failure_prior model mu_pos mu_total u up un _ _ (by norm_num) _ en
  intro T sure
  have c (x) : T.output test x=answer x := by
    have eq := sure x (mem_univ _) (up x)
    exact (of_decide_eq_true eq).symm
  let r := decide (headHard T=some 3)
  have costs (x : Input) : 1+(cost r x:ℝ) ≤ (T.depth test x:ℝ) := by exact_mod_cast classify T c x
  have ge := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (costs x) (up x).le)
  simp_rw [mul_add,mul_one,sum_add_distrib,un,ec] at ge
  change 7/3 < ∑x,u x*(T.depth test x:ℝ)
  linarith

theorem failure_limit :
    Tendsto (fun n : ℕ => Real.log (1-bestSuccess model (7/3) n)/(n:ℝ)) atTop (𝓝 (Real.log (4/7))) := by
  let E (n : ℕ) := 1-bestSuccess model (7/3) n
  let J := Real.log (7/4)
  have logbase : Real.log (4/7) = -J := by
    rw [show (4/7:ℝ)=(7/4:ℝ)⁻¹ by norm_num,Real.log_inv]
  change Tendsto (fun n : ℕ => Real.log (E n)/(n:ℝ)) atTop _
  rw [tendsto_order]
  have low {K : ℝ} (hk : J<K) : ∀ᶠ n : ℕ in atTop,(1/2:ℝ)*Real.exp (-K*n)≤E n := by
    obtain ⟨ρ,σ,rp,rs,sp,ss,h⟩ := full_lower hk
    have r := (tendsto_pow_atTop_nhds_zero_of_lt_one rp rs).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
    have s := (tendsto_pow_atTop_nhds_zero_of_lt_one sp ss).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
    filter_upwards [r,s] with n hr hs
    exact (mul_le_mul_of_nonneg_right (by linarith : (1/2:ℝ)≤1-ρ^n-σ^n) (Real.exp_nonneg _)).trans (h n)
  constructor
  · intro l hl;rw [logbase] at hl
    let K := (J-l)/2
    have hk : J<K := by dsimp [K];linarith
    have lt : l < -K := by dsimp [K];linarith
    have ev := (tendsto_const_div_atTop_nhds_zero_nat (Real.log (1/2:ℝ))).eventually_const_lt (show l+K<0 by linarith)
    filter_upwards [low hk,ev,eventually_gt_atTop 0] with n h hn np
    have nr := (Nat.cast_pos (α:=ℝ)).mpr np
    have L := Real.log_le_log (by positivity) h
    rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne',Real.log_exp] at L
    apply (lt_div_iff₀ nr).mpr;have := (lt_div_iff₀ nr).mp hn;nlinarith
  · intro l hl
    filter_upwards [low (K:=J+1) (by linarith),eventually_gt_atTop 0] with n h np
    have pos : 0<E n := (by positivity : 0<(1/2:ℝ)*Real.exp (-(J+1)*n)).trans_le h
    have L := Real.log_le_log pos (interleaving_upper n)
    rw [Real.log_pow] at L
    apply lt_of_le_of_lt _ hl;apply (div_le_iff₀ (Nat.cast_pos.mpr np)).mpr;linarith
#print axioms failure_limit
end
end QueryDiscount.Tagged
