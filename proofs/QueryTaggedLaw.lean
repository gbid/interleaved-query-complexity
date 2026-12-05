import QueryTaggedParity
import QueryAdaptiveTilt
namespace QueryDiscount.Tagged
noncomputable section
open Finset
open scoped BigOperators
def within (x : Input) : ℝ :=
  if flag x then (if test 3 x then 1/2 else 1/4)
  else (if test 3 x then 2/5 else 1/20)
def law (v : Fin 3→ℝ) (x : Input) := v (cat x)*within x
def base : Fin 3→ℝ := ![16/21,4/21,1/21]
def nums (risk : Bool) : Fin 3→ℕ := if risk then ![24,17,23] else ![21,34,9]
def altered (risk : Bool) (i : Fin 3) : ℝ := nums risk i / 64
def μ := law base
def ν (risk : Bool) := law (altered risk)
def fees (risk : Bool) (i : Fin 3) : ℕ := if i=0 then 0 else if risk then (if i=1 then 1 else 3) else 2
theorem fee_eq (r : Bool) (x : Input) : (cost r x)=fees r (cat x) := rfl
theorem within_pos (x : Input) : 0<within x := by unfold within;split <;> split <;> norm_num
theorem compressed (f : Fin 3→ℝ) : ∑ x : Input,within x*f (cat x)=∑ i,f i := by
  simp [Fintype.sum_prod_type,Fintype.sum_bool,Fin.sum_univ_succ,within,cat,flag,test]
  ring
theorem law_sum (v f : Fin 3→ℝ) : ∑x,law v x*f (cat x)=∑ i,v i*f i := by
  convert compressed (fun i => v i*f i) using 1
  apply sum_congr rfl;intro x _;dsimp [law];ring
theorem base_pos (i) : 0<base i := by fin_cases i <;> norm_num [base]
theorem alt_pos (r i) : 0<altered r i := by cases r <;> fin_cases i <;> norm_num [altered,nums]
theorem mu_pos (x) : 0<μ x := mul_pos (base_pos _) (within_pos _)
theorem nu_pos (r x) : 0<ν r x := mul_pos (alt_pos _ _) (within_pos _)
theorem mu_total : ∑x,μ x=1 := by
  have E := law_sum base (fun _ => 1)
  norm_num [μ,Fin.sum_univ_succ,base] at E ⊢;exact E
theorem nu_total (r) : ∑x,ν r x=1 := by
  have E := law_sum (altered r) (fun _ => 1)
  cases r <;> norm_num [ν,Fin.sum_univ_succ,altered,nums] at E ⊢ <;> exact E
theorem min_atom (x) : 1/84≤μ x := by
  obtain ⟨b,i⟩ := x
  cases b <;> fin_cases i <;> norm_num [μ,law,base,cat,within,test,flag]
theorem mean_cost (r : Bool) : (∑x,ν r x*(cost r x:ℝ))=86/64 := by
  rw [show (fun x => ν r x*(cost r x:ℝ)) = (fun x => law (altered r) x*(fees r (cat x):ℝ)) from rfl,law_sum (altered r) (fun i => (fees r i:ℝ))]
  cases r <;> norm_num [Fin.sum_univ_succ,altered,nums,fees]

noncomputable def entropy (r : Bool) := ∑ x,ν r x*Real.log (ν r x/μ x)
theorem entropy_lt (r : Bool) : entropy r<Real.log (7/4) := by
  have ratio (x) : ν r x/μ x = altered r (cat x)/base (cat x) := by
    unfold ν μ law;field_simp [(within_pos x).ne',(base_pos _).ne']
  have eq : entropy r=∑ i,altered r i*Real.log (altered r i/base i) := by
    unfold entropy;simp_rw [ratio];exact law_sum (altered r) (fun i => Real.log (altered r i/base i))
  let a := nums r
  let z i := altered r i/base i
  have zp i : 0<z i := div_pos (alt_pos _ _) (base_pos _)
  have size : (∏ i,z i^(a i))<(7/4:ℝ)^64 := by
    cases r <;> norm_num [Fin.prod_univ_succ,z,a,altered,nums,base]
  have lt := Real.log_lt_log (prod_pos (fun i _ => pow_pos (zp i) _)) size
  rw [Real.log_prod (fun i _ => (pow_pos (zp i) (a i)).ne'),Real.log_pow] at lt
  simp_rw [Real.log_pow] at lt
  rw [eq]
  have e : (∑ i,altered r i*Real.log (z i))*64 = ∑ i,(a i:ℝ)*Real.log (z i) := by
    rw [sum_mul];apply sum_congr rfl;intro i _;dsimp [altered,a];ring
  change (∑ i,altered r i*Real.log (z i))<_
  norm_num at lt;linarith
theorem strict_sequential :
    ∃ K ρ σ : ℝ,K<Real.log (7/4) ∧ 0≤ρ ∧ ρ<1 ∧ 0≤σ ∧ σ<1 ∧
      ∀ n (P : Adaptive.Plan Input Bool n),
        (1-ρ^n-σ^n)*Real.exp (-K*n) ≤
          ∑ w,if (4/3:ℝ)*n<Adaptive.payoff (fun r x => (cost r x:ℝ)) P w
              then Adaptive.weight (fun _ => μ) P w else 0 := by
  let K := (max (entropy false) (entropy true)+Real.log (7/4))/2
  have sm : max (entropy false) (entropy true)<Real.log (7/4) := max_lt (entropy_lt _) (entropy_lt _)
  have kl (r : Bool) : entropy r<K := by
    cases r <;> dsimp only [K] <;> linarith [le_max_left (entropy false) (entropy true),le_max_right (entropy false) (entropy true)]
  have cp (r : Bool) : (4/3:ℝ)<∑ x,ν r x*(cost r x:ℝ) := by rw [mean_cost];norm_num
  obtain ⟨ρ,σ,h⟩ := Adaptive.sequential_converse μ ν (fun r x => (cost r x:ℝ)) mu_pos nu_pos nu_total (4/3) K cp kl
  exact ⟨K,ρ,σ,by dsimp only [K];linarith,h⟩
#print axioms strict_sequential
end
end QueryDiscount.Tagged
