import QueryWidthClockRepair

namespace QueryDiscount.WidthInventoryTime
open Finset WidthClockRepair
open scoped BigOperators

/-- A signed nonroot inventory with bounded negative coordinates controls
every bounded residual variance potential by its occupied mass plus tolerance. -/
theorem potential {S : Type} (states : Finset S) (I V : S → ℝ)
    {α tolerance slack P : ℝ} (p : 0 ≤ P) (ht : 0 ≤ tolerance)
    (floorBound : ∀ s ∈ states, -tolerance ≤ I s)
    (width : ∑ s ∈ states, I s ≤ α+slack)
    (values : ∀ s ∈ states, |V s| ≤ P) :
    |∑ s ∈ states,I s*V s| ≤ P*(α+slack+2*states.card*tolerance) := by
  have row (s) (hs : s ∈ states) : |I s| ≤ I s+2*tolerance := by
    exact abs_le.mpr ⟨by linarith [floorBound s hs],by linarith⟩
  have mass := sum_le_sum row
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at mass
  calc
    _ ≤ ∑ s ∈ states,|I s*V s| := abs_sum_le_sum_abs ..
    _ ≤ ∑ s ∈ states,|I s| * P := by
      apply sum_le_sum;intro s hs
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (values s hs) (abs_nonneg _)
    _ = (∑ s ∈ states,|I s|)*P := (sum_mul ..).symm
    _ ≤ _ := by
      have h : (∑ s ∈ states, |I s|) ≤ α+slack+2*states.card*tolerance := by linarith
      simpa [mul_comm] using mul_le_mul_of_nonneg_right h p

/-- From both local variance potentials to the repaired serial clock at
physical completion. L and H here are the root *variances*. -/
theorem endpoint (target W Plo Phi : ℕ → ℝ) {L H E tol : ℝ} (lp : 0<L) (lh : L≤H)
    (ep : 0≤E) (abLo : ∀ k, |Plo k| ≤ E) (abHi : ∀ k, |Phi k| ≤ E)
    (locLo : ∀ k, (1-target k)*L+Plo k-((1-target (k+1))*L+Plo (k+1)) ≤ W (k+1)-W k)
    (locHi : ∀ k, W (k+1)-W k ≤ (1-target k)*H+Phi k-((1-target (k+1))*H+Phi (k+1)))
    (k : ℕ) (finished : |target k-1| ≤ tol) :
    |repaired target (fun j => W j/H) (fun j => W j/L) k-1| ≤ tol+2*E/L := by
  have hp := lp.trans_le lh
  have inc : Monotone (fun j => W j+(1-target j)*L+Plo j) := by
    apply monotone_nat_of_le_succ; intro j; linarith [locLo j]
  have dec : Antitone (fun j => W j+(1-target j)*H+Phi j) := by
    apply antitone_nat_of_succ_le; intro j; linarith [locHi j]
  have low (j) (hj : j≤k) : W k/H-W j/H ≤ target k-target j+2*E/L := by
    rw [←sub_div]
    have h₁ : W k-W j ≤ (target k-target j)*H+2*E := by
      have h := dec hj
      dsimp at h
      nlinarith only [h,(abs_le.mp (abHi k)).1,(abs_le.mp (abHi j)).2]
    have cap : 2*E/H ≤ 2*E/L :=
      div_le_div_of_nonneg_left (by positivity) lp lh
    calc
      _ ≤ ((target k-target j)*H+2*E)/H := div_le_div_of_nonneg_right h₁ hp.le
      _ = target k-target j+2*E/H := by rw [add_div,mul_div_cancel_right₀ _ hp.ne']
      _ ≤ _ := by linarith
  have high (j) (hj : j≤k) : target k-target j-2*E/L ≤ W k/L-W j/L := by
    rw [←sub_div, le_div_iff₀ lp,sub_mul,div_mul_cancel₀ _ lp.ne']
    have h := inc hj
    dsimp at h
    nlinarith only [h,(abs_le.mp (abLo j)).1,(abs_le.mp (abLo k)).2]
  have track := tracking target (fun j => W j/H) (fun j => W j/L) k low high
  exact (abs_sub_le _ (target k) _).trans (by linarith)

#print axioms potential
#print axioms endpoint
end QueryDiscount.WidthInventoryTime
