import QueryExponentBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z]

theorem score_subprob (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) {h : ℝ} (p : 0≤h) (small : h≤1) :
    score M h U T ≤ ∑ x ∈ U,M.mass x := by
  apply sum_le_sum;intro x _;split
  · exact mul_le_of_le_one_right (M.nonneg x) (pow_le_one₀ p small)
  · exact M.nonneg x

theorem zero_budget (M : Model X Q Z) (norm : ∑ x,M.mass x=1) (total : ∀ x,∃ z,M.valid x z=true) :
    ∃ (s H : ℝ),0≤s ∧ 0<H ∧ H=envelope M univ 0 s ∧
      (∀ r : ℝ,0≤r → H≤envelope M univ 0 r) ∧ ∀ n : ℕ,bestSuccess M 0 n=H^n := by
  classical
  let g (z : Z) := ∑ x,accepted M (.leaf z) x
  let H := univ.sup' univ_nonempty g
  obtain ⟨z,_,e⟩ := (univ:Finset Z).exists_mem_eq_sup' univ_nonempty g
  have gz : g z=H := e.symm
  obtain ⟨w,hw⟩ := positive_guess M norm total
  have hp : 0<H := hw.trans_le (le_sup' g (mem_univ w))
  have leaf (h : ℝ) (w : Z) : score M h univ (.leaf w)=g w := by simp [score,g,accepted,Tree.depth]
  have hl : H≤1 := (gz.symm.trans (leaf 1 z).symm).trans_le ((score_subprob M univ (.leaf z) (h:=1) zero_le_one le_rfl).trans_eq norm)
  let s := -Real.log H
  have sp : 0≤s := neg_nonneg.mpr (Real.log_nonpos hp.le hl)
  have ex : Real.exp (-s)=H := by simp [s,Real.exp_log hp]
  have lower (r : ℝ) : H ≤ envelope M univ 0 r := by
    rw [envelope_formula];simp only [mul_zero,Real.exp_zero,one_mul]
    rw [←gz,←leaf (Real.exp (-r)) z]
    exact score_le _ _ _ (leaf_mem z _)
  have eq : H=envelope M univ 0 s := by
    apply le_antisymm (lower s)
    rw [envelope_formula,ex];simp only [mul_zero,Real.exp_zero,one_mul]
    apply sup'_le _ _
    intro T _
    cases T with
    | leaf w => rw [leaf];exact le_sup' g (mem_univ _)
    | ask q A B =>
      rw [score_ask]
      apply mul_le_of_le_one_right hp.le
      apply le_trans (add_le_add (score_subprob M _ A hp.le hl) (score_subprob M _ B hp.le hl))
      unfold yes no
      rw [sum_filter_add_sum_filter_not,norm]
  refine ⟨s,H,sp,hp,eq,fun r _ => lower r,?_⟩
  intro n
  apply le_antisymm
  · rw [eq];exact best_discount _ _ le_rfl _ sp n
  · let T : Tree (Fin n × Q) (Fin n → Z) := .leaf (fun _ => z)
    have sl : successMass (copies M (Fin n)) (blocks univ n) T=H^n := by
      change successMass _ _ (.leaf _) = _
      have fac := leaf_factor M 1 (fun _ : Fin n => (univ:Finset X)) (fun _ => z)
      simp only [leaf,gz,prod_const,card_univ,Fintype.card_fin] at fac
      simpa only [successMass,accepted,score,one_pow,mul_one,blocks] using fac
    exact le_csSup (upper_one _ norm _ n) (show H^n ∈ achievable M 0 n from ⟨T,fun _ => by simp [T,Tree.depth],sl⟩)

theorem exact_exponent (M : Model X Q Z) (norm : ∑ x,M.mass x=1) (total : ∀ x,∃ z,M.valid x z=true)
    {t : ℝ} (tp : 0≤t) :
    ∃ (s H C : ℝ) (D : ℕ),0≤s ∧ 0<H ∧ 0<C ∧ H=envelope M univ t s ∧
      (∀ r : ℝ,0≤r → H≤envelope M univ t r) ∧ ∀ n : ℕ,0<n →
      bestSuccess M t n ≤ H^n ∧ H^n ≤ (n+1:ℝ)^D*C*bestSuccess M t n := by
  rcases tp.eq_or_lt with eq|strict
  · subst t
    obtain ⟨s,H,sp,hp,h,low,e⟩ := zero_budget M norm total
    exact ⟨s,H,1,0,sp,hp,zero_lt_one,h,low,fun n _ => by simp [e]⟩
  obtain ⟨z,hz⟩ := positive_guess M norm total
  obtain ⟨s,sp,hp,low,A,_,B,_,ea,eb,ha,hb⟩ := minimizing_discount M univ strict z hz
  obtain ⟨θ,θp,θl,lo,ac⟩ := mix_slopes ha hb
  obtain ⟨C,D,cp,lower⟩ := mixed_atoms M norm t s _ strict.le sp hp A B θ θp θl ea eb lo ac
  exact ⟨s,_,C,D,sp,hp,cp,rfl,low,fun n np => ⟨best_discount M t strict.le s sp n,lower n np⟩⟩

#print axioms zero_budget
#print axioms exact_exponent
end QueryDiscount
