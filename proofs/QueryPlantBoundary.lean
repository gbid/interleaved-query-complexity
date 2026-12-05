import QueryPlantWitness
namespace QueryDiscount.Plant
open Finset Filter
open scoped BigOperators Topology
theorem mean_cost : ∀x,(∑r : R,(order r).depth test x)≤24 ∧
    (critical x=false→(∑r : R,(order r).depth test x)<24) := by decide
theorem threshold (p : X→ℝ) (nn : ∀x,0≤p x) (norm : ∑x,p x=1) :
    ∃ρ : ℝ,0≤ρ ∧ ρ<1 ∧ ∀n,1-bestSuccess (prior p nn) 3 n≤ρ^n := by
  by_cases out : ∃x,0<p x ∧ critical x=false
  · obtain ⟨j,jp,hj⟩ := out
    let d (r : R) := ∑x,p x*((order r).depth test x:ℝ)
    have avg : ∑r,d r<24 := calc
      _ = ∑x,p x*(∑r : R,((order r).depth test x:ℝ)) := by unfold d;rw [sum_comm];simp [mul_sum]
      _ < ∑x,p x*24 := sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (by exact_mod_cast (mean_cost x).1) (nn x))
        ⟨j,mem_univ _,mul_lt_mul_of_pos_left (by exact_mod_cast (mean_cost j).2 hj) jp⟩
      _ = _ := by rw [←sum_mul,norm,one_mul]
    obtain ⟨r,lt⟩ : ∃ r : R,d r<3 := by
      by_contra! no;have z := sum_le_sum (s:=univ) (fun r _ => no r);simp [R] at z;linarith
    let M := prior p nn
    obtain ⟨ρ,rp,rs,all⟩ := distributional_achieve M univ norm (order r) (by
      intro x _ _;simp [M,prior,reweight,model,order_valid,test]) false (by norm_num : (0:ℝ)≤3) (by simpa [expected,M,prior,reweight,model,d] using lt)
    refine ⟨ρ,rp,rs,fun n => ?_⟩
    obtain ⟨T,fit,good⟩ := all n
    have mem : successMass (copies M (Fin n)) (blocks univ n) T∈achievable M 3 n := ⟨T,fit,rfl⟩
    have z := good.trans (le_csSup (upper_one M norm 3 n) mem);change _≤bestSuccess M 3 n at z;linarith
  · have face (x) (xp : 0<p x) : critical x=true := by cases h : critical x;exact False.elim (out ⟨x,xp,h⟩);rfl
    exact ⟨0,le_rfl,zero_lt_one,fun n => by rw [iid_face p nn norm face (by norm_num : (0:ℝ)≤3) n,sub_self];positivity⟩
theorem at_one : duration 1=3 ∧ entropy 1=0 := by
  constructor
  · norm_num [duration]
  · rw [entropy_base one_pos,base,hard_formula one_pos,total_formula];norm_num
theorem parameters {t : ℝ} (low : 3≤t) (hi : t<4) :
    let q := (t-2)/(4-t)
    1≤q ∧ duration q=t ∧ (3<t→1<q) := by
  intro q;have pp : 0<4-t := by linarith
  have one : 1≤q := (le_div_iff₀ pp).mpr (by linarith)
  refine ⟨one,?_,fun strict => (lt_div_iff₀ pp).mpr (by linarith)⟩
  have yp : 0<1+q := by linarith
  apply (eq_sub_iff_add_eq.mp ?_) 
  · dsimp [duration,q];field_simp;ring
theorem all_mid_rates {t : ℝ} (low : 3≤t) (hi : t<4) :
    let q := (t-2)/(4-t)
    Tendsto (fun n : ℕ => -Real.log (Cert.Ew model t n)/n) atTop (𝓝 (entropy q)) ∧
    (∀ (p : X→ℝ) (nn : ∀x,0≤p x),(∑x,p x)=1→∃ρ : ℝ,0≤ρ ∧ ρ<Real.exp (-entropy q) ∧ ∀n,1-bestSuccess (prior p nn) t n≤ρ^n) ∧
    (∀ε : ℝ,0<ε→∃ (p : X→ℝ) (pp : ∀x,0<p x),(∑x,p x)=1 ∧ ∀ᶠ n : ℕ in atTop,
      Real.exp (-(entropy q+ε)*n)≤1-bestSuccess (prior p (fun x => (pp x).le)) t n) := by
  intro q;obtain ⟨one,eq,strict⟩ := parameters low hi
  refine ⟨eq ▸ worst_limit one,?_,fun ε ep => eq ▸ approximating_iid (zero_lt_one.trans_le one) ep⟩
  intro p nn norm
  rcases low.eq_or_lt with same|greater
  · subst t
    have qr : q=1 := by norm_num [q]
    rw [qr,at_one.2];simpa using threshold p nn norm
  · exact eq ▸ (nonattainment (strict greater) p nn norm).2
#print axioms all_mid_rates
end QueryDiscount.Plant
