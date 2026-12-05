import QueryRiskMoment
import QueryFairProgram

namespace QueryDiscount.Fair
open Finset RiskMoment
open scoped BigOperators

theorem margin_price (s : ℝ) (hs : 0 ≤ s) (T : Tree Q Bool) (ht : Exact model univ T) :
    (57/100:ℝ) * Real.exp (s*(39/10)) ≤ score model (Real.exp s) univ T := by
  have truth (x : X) : T.output test x=ans x := by
    have e := ht x (mem_univ _)
    change decide (ans x=T.output test x)=true at e
    exact (of_decide_eq_true e).symm
  obtain ⟨r,e,h⟩ := physical_quantile T truth
  let a : Action := (r,e)
  let d (x : X) : ℝ := T.depth test x
  have cmp (x : X) : fee a x ≤ d x := Nat.cast_le.mpr (h x)
  have mean_eq : (∑x,ν a x*fee a x) = 39/10 := by
    simp only [ν,fee,alt,costs]
    rw [Equiv.sum_comp a.2 (fun x => tilt a.1 (layer a.1 x)*(depths a.1 (layer a.1 x):ℝ)),
      group a.1 (fun j => tilt a.1 j*(depths a.1 j:ℝ))]
    cases a.1 <;> norm_num [sizes,nums,tilt,depths,Fin.sum_univ_succ]
  have work := mean_eq.ge.trans (sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (cmp x) (nu_pos a x).le))
  let C := (57/100:ℝ)*Real.exp (s*(39/10))
  have cp : 0<C := by dsimp [C];positivity
  let g (x : X) := s*d x - Real.log (ν a x/μ x) - Real.log C
  have scaleLog : Real.log C = -Real.log (100/57) + s*(39/10) := by
    rw [show C=(100/57:ℝ)⁻¹*Real.exp (s*(39/10)) by dsimp [C];ring,
      Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
  have mean : 0 ≤ ∑x, ν a x * g x := by
    simp only [g,mul_sub,mul_left_comm (ν a _) s,sum_sub_distrib,←mul_sum,←sum_mul,nu_total,one_mul,scaleLog]
    linarith [entropy a,mul_le_mul_of_nonneg_left work hs]
  have tilt (x : X) : C*(ν a x*Real.exp (g x))=μ x*Real.exp (s*d x) := by
    dsimp [g]
    rw [Real.exp_sub,Real.exp_sub,Real.exp_log cp,Real.exp_log (div_pos (nu_pos _ _) (mu_pos _))]
    field_simp [cp.ne',(nu_pos a x).ne',(mu_pos x).ne']
  have tangent := sum_le_sum (s:=univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (Real.add_one_le_exp (g x)) (nu_pos a x).le)
  simp only [mul_add,mul_one,sum_add_distrib,nu_total] at tangent
  have total : 1 ≤ ∑ x, ν a x*Real.exp (g x) := by linarith
  have fin := mul_le_mul_of_nonneg_left total cp.le
  rw [mul_one,mul_sum] at fin
  simp_rw [tilt] at fin
  change C ≤ ∑x∈univ,if model.valid x (T.output model.test x) then _ else 0
  simpa only [model,truth,decide_true,ite_true,←Real.exp_nat_mul,d,mul_comm s] using fin

theorem one_price (s : ℝ) (hs : 0 ≤ s) (T : Tree Q Bool) (ht : Exact model univ T) :
    (57/100:ℝ) * Real.exp (s*(35/9)) ≤ score model (Real.exp s) univ T := by
  apply le_trans _ (margin_price s hs T ht)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by norm_num : (35/9:ℝ)≤39/10) hs)) (by norm_num)

theorem deadline_price_gap (n : ℕ) (s : ℝ) (hs : 0 ≤ s)
    (T : Tree (Fin n × Q) (Fin n → Bool)) (ht : Exact (copies model (Fin n)) univ T) :
    1-bestSuccess model (35/9) n ≤ (9/16:ℝ)^n ∧
    (57/100:ℝ)^n ≤ Real.exp (-(s*(35/9)*n)) * score (copies model (Fin n)) (Real.exp s) univ T := by
  refine ⟨interleaving_upper n,?_⟩
  let B : Tree Q Bool := probe.substitute id (rest false)
  have ex : Exact model univ B := by
    intro x _
    have out := substitute_output probe id (rest false) test test x x (fun _ => rfl)
    rw [(probe_ok x).1,(rest_ok false x).1] at out
    change decide (ans x=B.output test x)=true
    exact decide_eq_true out.symm
  obtain ⟨A,hA,_,_,_,lower⟩ := exact_moment_product model (Real.one_le_exp hs) ⟨B,ex⟩ n
  have p := one_price s hs A hA
  have L := (pow_le_pow_left₀ (by positivity) p n).trans (lower T ht)
  rw [mul_pow,←Real.exp_nat_mul] at L
  rw [Real.exp_neg,←div_eq_inv_mul,le_div_iff₀ (Real.exp_pos _)]
  simpa only [mul_comm (n:ℝ) (s*(35/9))] using L

#print axioms deadline_price_gap
end QueryDiscount.Fair
