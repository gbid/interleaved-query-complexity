import QueryFairSort
namespace QueryDiscount.Fair
noncomputable section
open Finset
open scoped BigOperators
def μ (_ : X) : ℝ := 1/32
def layer (r : Bool) (x : X) : Fin 4 := if x.val<16 then 0 else if !r then 1 else if x.val<24 then 1 else if x.val<28 then 2 else 3
def nums (r : Bool) : Fin 4→ℕ := if r then ![3,7,7,13] else ![1,29,0,0]
def sizes (r : Bool) : Fin 4→ℕ := if r then ![16,8,4,4] else ![16,16,0,0]
def depths (r : Bool) : Fin 4→ℕ := if r then ![1,3,4,5] else ![1,4,0,0]
def tilt (r : Bool) (j : Fin 4) : ℝ := nums r j/(30*(sizes r j:ℝ))
def alt (r : Bool) (x : X) := tilt r (layer r x)
abbrev Action := Bool×Equiv.Perm X
def ν (a : Action) (x : X) := alt a.1 (a.2 x)
def fee (a : Action) (x : X) := (template a.1 (a.2 x):ℝ)
theorem layers : ∀r j,(univ.filter (fun x : X => layer r x=j)).card=sizes r j := by decide
theorem costs : ∀r x,template r x=depths r (layer r x) := by decide
theorem mu_pos (x : X) : 0<μ x := by norm_num [μ]
theorem mu_total : ∑x,μ x=1 := by norm_num [μ,X]
theorem nu_pos (a : Action) (x : X) : 0<ν a x := by
  have good : ∀r x,0<nums r (layer r x) ∧ 0<sizes r (layer r x) := by decide
  obtain ⟨p,q⟩ := good a.1 (a.2 x)
  unfold ν alt tilt;positivity
theorem group (r : Bool) (f : Fin 4→ℝ) : ∑x : X,f (layer r x)=∑j,(sizes r j:ℝ)*f j := by
  rw [←sum_fiberwise univ (layer r) (fun x => f (layer r x))]
  apply sum_congr rfl;intro j _
  calc
    _ = ∑x∈univ.filter (fun x : X => layer r x=j),f j := by
      apply sum_congr rfl;intro x hx;rw [(mem_filter.mp hx).2]
    _ = _ := by simp [layers]
theorem nu_total (a : Action) : ∑x,ν a x=1 := by
  unfold ν;rw [Equiv.sum_comp,show (∑x,alt a.1 x)=_ from group a.1 (tilt a.1)]
  cases a.1 <;> norm_num [sizes,nums,tilt,Fin.sum_univ_succ]
theorem drift (a : Action) : (35/9:ℝ)<∑x,ν a x*fee a x := by
  simp only [ν,fee,alt,costs]
  rw [Equiv.sum_comp a.2 (fun x => tilt a.1 (layer a.1 x)*(depths a.1 (layer a.1 x):ℝ)),
    group a.1 (fun j => tilt a.1 j*(depths a.1 j:ℝ))]
  cases a.1 <;> norm_num [sizes,nums,tilt,depths,Fin.sum_univ_succ]
def ratio (r : Bool) (j : Fin 4) : ℝ := if sizes r j=0 then 1 else tilt r j*32
theorem entropy (a : Action) : (∑x,ν a x*Real.log (ν a x/μ x))<Real.log (100/57) := by
  let r := a.1
  have rp (j : Fin 4) : 0<ratio r j := by
    cases e : r <;> fin_cases j <;> norm_num [ratio,tilt,nums,sizes]
  have bound : (∏j,(ratio r j)^(nums r j))<(100/57:ℝ)^30 := by
    cases e : r <;> norm_num [ratio,tilt,nums,sizes,Fin.prod_univ_succ]
  have lt := Real.log_lt_log (prod_pos (fun j _ => pow_pos (rp j) _)) bound
  rw [Real.log_prod (fun j _ => (pow_pos (rp j) (nums r j)).ne'),Real.log_pow] at lt
  simp_rw [Real.log_pow] at lt
  have rz (x : X) : alt r x/μ x=ratio r (layer r x) := by
    have size_pos : ∀c y,0<sizes c (layer c y) := by decide
    simp [ratio,(size_pos r x).ne',μ,alt]
  change (∑x,alt r (a.2 x)*Real.log (alt r (a.2 x)/μ (a.2 x)))<_
  rw [Equiv.sum_comp a.2 (fun x => alt r x*Real.log (alt r x/μ x))]
  simp_rw [rz];rw [show (∑x,alt r x*Real.log (ratio r (layer r x)))=_ from group r (fun j => tilt r j*Real.log (ratio r j))]
  have e : (∑j,(sizes r j:ℝ)*(tilt r j*Real.log (ratio r j)))*30=∑j,(nums r j:ℝ)*Real.log (ratio r j) := by
    rw [sum_mul];apply sum_congr rfl;intro j _
    cases r <;> fin_cases j <;> norm_num [tilt,nums,sizes] <;> ring
  norm_num at lt;linarith
end
end QueryDiscount.Fair
