import QueryAdversarialExponent
namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

theorem adversarial_zero_price (M : Model X Q Z) (total : ∀x,∃z,M.valid x z=true) :
    let V := sSup (guaranteedBudget M 0)
    0<V ∧ (∃ s : ℝ,0≤s ∧ adversarialPrice M 0 s=V) ∧
      V=sInf (adversarialPrice M 0 '' Set.Ici 0) := by
  classical
  intro V
  obtain ⟨L,A,μ,mp,lp,eq,ag,norm,hard⟩ := discounted_game M (h:=0) le_rfl zero_le_one
  have v : V=L := by dsimp [V];rw [zero_game_budget,←eq]
  have pos : 0<L := by
    rw [eq];apply lt_of_lt_of_le (inv_pos.mpr (show (0:ℝ)<Fintype.card Z by exact_mod_cast Fintype.card_pos (α:=Z)))
    exact le_csSup (discount_ceiling M le_rfl zero_le_one) (uniform_guess M total 0)
  have small : L≤1 := by rw [←v];apply csSup_le ⟨_,budget_nonempty _ _⟩;intro b m;obtain ⟨P,_,h⟩ := m
                         apply (h (Classical.choice ‹Nonempty X›)).trans
                         apply le_trans _ (le_of_eq (P.mean_const 1));apply P.mono
                         intro _ _;unfold successAt;split <;> norm_num
  have bottom (r : ℝ) (rp : 0≤r) : L≤adversarialPrice M 0 r := by
    unfold adversarialPrice;simp only [mul_zero,Real.exp_zero,one_mul]
    apply le_csSup (discount_ceiling M (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr rp)))
    refine ⟨A,?_⟩;intro x
    apply (ag x).trans;apply A.mono;intro u _
    unfold discountedAt;split
    · exact pow_le_pow_left₀ le_rfl (Real.exp_nonneg _) _
    · exact le_rfl
  let s := -Real.log L
  have sp : 0≤s := neg_nonneg.mpr (Real.log_nonpos pos.le small)
  have h : Real.exp (-s)=L := by simp [s,Real.exp_log pos]
  have hit : adversarialPrice M 0 s=L := by
    apply le_antisymm _ (bottom s sp)
    unfold adversarialPrice;simp only [mul_zero,Real.exp_zero,one_mul,h]
    let N := reweight M μ mp
    have cap (T : Tree Q Z) : score N L univ T≤L := by
      cases T with
      | leaf z => simpa [N,score,Tree.depth] using hard (.leaf z)
      | ask q U W =>
        rw [score_ask];apply mul_le_of_le_one_right pos.le
        apply le_trans (add_le_add (score_subprob N _ U pos.le small) (score_subprob N _ W pos.le small))
        unfold yes no
        rw [sum_filter_add_sum_filter_not];exact norm.le
    apply csSup_le ⟨_,uniform_guess M total L⟩
    intro b mem;obtain ⟨P,success⟩ := mem
    calc
      b = (∑x,μ x)*b := by rw [norm,one_mul]
      _ ≤ ∑x,μ x*P.mean (discountedAt M L x) := by
        rw [sum_mul];exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (success x) (mp x))
      _ = P.mean (score N L univ) := (aggregate_discount N L _ _).symm
      _ ≤ P.mean (fun _ => L) := P.mono _ _ (fun r _ => cap _)
      _ = _ := P.mean_const _
  have mem : adversarialPrice M 0 s ∈ adversarialPrice M 0 '' Set.Ici 0 := ⟨s,sp,rfl⟩
  rw [v]
  refine ⟨pos,⟨s,sp,hit⟩,le_antisymm (le_csInf ⟨_,mem⟩ (fun _ ⟨r,rp,hr⟩ => hr ▸ bottom r rp)) ?_⟩
  have bounded : BddBelow (adversarialPrice M 0 '' Set.Ici 0) := ⟨L,fun _ ⟨r,rp,hr⟩ => hr ▸ bottom r rp⟩
  exact (csInf_le bounded mem).trans_eq hit

theorem adversarial_exponent (M : Model X Q Z) (total : ∀x,∃z,M.valid x z=true) {t : ℝ} (tp : 0≤t) :
    let H := sInf (adversarialPrice M t '' Set.Ici 0)
    let P (n : ℕ) := sSup (guaranteedBudget (copies M (Fin n)) ⌊t*n⌋₊)
    (∃ C : ℝ,∃ d : ℕ,0<H ∧ 0<C ∧ ∀ n : ℕ,0<n → P n≤H^n ∧ H^n≤C*(n+1:ℝ)^d*P n) ∧
      Tendsto (fun n : ℕ => Real.log (P n)/(n:ℝ)) atTop (𝓝 (Real.log H)) := by
  classical
  intro H P
  have estimate : ∃ C : ℝ,∃ d : ℕ,0<H ∧ 0<C ∧ ∀ n : ℕ,0<n → P n≤H^n ∧ H^n≤C*(n+1:ℝ)^d*P n := by
    rcases tp.eq_or_lt with rfl|strict
    · obtain ⟨hp,_,eq⟩ := adversarial_zero_price M total
      refine ⟨1,0,by simpa only [H,←eq] using hp,zero_lt_one,?_⟩
      intro n _;have same : P n=H^n := by simpa [P,H,←eq] using adversarial_zero_budget M n
      simp [same]
    · exact positive_adversarial_exponent M total strict
  refine ⟨estimate,?_⟩
  obtain ⟨C,d,hp,cp,h⟩ := estimate
  exact sandwich_exponent P hp cp d (fun n hn => ⟨(h n hn).1,by simpa only [mul_comm C] using (h n hn).2⟩)

#print axioms adversarial_zero_price
#print axioms adversarial_exponent
end QueryDiscount
