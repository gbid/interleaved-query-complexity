import QueryMarginalDomination
namespace QueryDiscount.MarginalKernel
open Finset
open scoped BigOperators
noncomputable section
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

theorem cylinder_nonneg (S : Finset I) (w y : I→X) : 0≤cylinder S w y := by
  apply prod_nonneg;intro i _;unfold hit;split <;> norm_num

/-- k fixed marginal rows upper-bound the likelihood ratio by a factor
depending on just the n-k omitted rows. -/
theorem pointwise_ceiling (P : Cert.Law (I→X)) (p : Cert.Law X) (S : Finset I)
    (matchLaw : ∀w,(∑x,P.p x*cylinder S w x)=marginal p.p S w)
    {a : ℝ} (an : 0≤a) (low : ∀x,a≤p.p x) (w : I→X) :
    a^(Fintype.card I-S.card)*P.p w≤mass p.p w := by
  classical
  have self : cylinder S w w=1 := by simp [cylinder,hit]
  have z:= single_le_sum (s:=univ) (fun x _ => mul_nonneg (P.nn x) (cylinder_nonneg S w x)) (mem_univ w)
  rw [self,mul_one,matchLaw] at z
  have rest : a^(Fintype.card I-S.card)≤∏i∈(univ\S),p.p (w i) := by
    have d := prod_le_prod₀ (s:=(univ\S)) (fun _ _ => an) (fun i _ => low (w i))
    simpa [card_sdiff_of_subset (subset_univ S)] using d
  have all := mul_le_mul rest z (P.nn _) (prod_nonneg (fun i _ => p.nn (w i)))
  exact all.trans_eq (by
    unfold mass marginal;exact prod_sdiff (subset_univ S))

theorem risk_ceiling (P : Cert.Law (I→X)) (p : Cert.Law X) (S : Finset I)
    (matchLaw : ∀w,(∑x,P.p x*cylinder S w x)=marginal p.p S w)
    {a : ℝ} (an : 0≤a) (low : ∀x,a≤p.p x) (risk : (I→X)→ℝ) (rn : ∀x,0≤risk x) :
    a^(Fintype.card I-S.card)*(∑x,P.p x*risk x)≤∑x,mass p.p x*risk x := by
  rw [mul_sum];apply sum_le_sum;intro x _;rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (pointwise_ceiling P p S matchLaw an low x) (rn x)
#print axioms risk_ceiling
end
end QueryDiscount.MarginalKernel
