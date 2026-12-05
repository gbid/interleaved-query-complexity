import QueryPacketInventory

namespace QueryDiscount.WidthClockRepair

/-- Move toward the target only as far as the two permitted clock increments allow. -/
noncomputable def repaired (target lower upper : ℕ → ℝ) : ℕ → ℝ
  | 0 => target 0
  | k+1 =>
    let prev := repaired target lower upper k
    max (prev + (lower (k+1)-lower k))
      (min (target (k+1)) (prev + (upper (k+1)-upper k)))

theorem increments (target lower upper : ℕ → ℝ) (k : ℕ)
    (ordered : lower (k+1)-lower k ≤ upper (k+1)-upper k) :
    lower (k+1)-lower k ≤ repaired target lower upper (k+1)-repaired target lower upper k ∧
    repaired target lower upper (k+1)-repaired target lower upper k ≤ upper (k+1)-upper k := by
  rw [repaired]
  constructor
  · linarith [le_max_left (repaired target lower upper k+(lower (k+1)-lower k))
                (min (target (k+1)) (repaired target lower upper k+(upper (k+1)-upper k)))]
  · apply sub_le_iff_le_add.mpr
    apply max_le
    · linarith
    · linarith [min_le_right (target (k+1)) (repaired target lower upper k+(upper (k+1)-upper k))]

private theorem witnesses (target lower upper : ℕ → ℝ) (k : ℕ) :
    (∃ i ≤ k, repaired target lower upper k ≤ target i + lower k - lower i) ∧
    (∃ j ≤ k, target j + upper k - upper j ≤ repaired target lower upper k) := by
  induction k with
  | zero => exact ⟨⟨0,le_rfl,by simp [repaired]⟩,⟨0,le_rfl,by simp [repaired]⟩⟩
  | succ k ih =>
    obtain ⟨⟨i,hi,hu⟩,⟨j,hj,hl⟩⟩ := ih
    constructor
    · by_cases h : repaired target lower upper (k+1) ≤ target (k+1)
      · exact ⟨k+1,le_rfl,by linarith⟩
      · refine ⟨i,Nat.le_succ_of_le hi,?_⟩
        rw [repaired] at h ⊢
        exact max_le (by linarith)
          (by have a := min_le_left (target (k+1)) (repaired target lower upper k+(upper (k+1)-upper k))
              rcases lt_max_iff.mp (lt_of_not_ge h) with a'|a' <;> linarith)
    · by_cases h : target (k+1) ≤ repaired target lower upper (k+1)
      · exact ⟨k+1,le_rfl,by linarith⟩
      · refine ⟨j,Nat.le_succ_of_le hj,?_⟩
        rw [repaired] at h ⊢
        apply le_trans _ (le_max_right ..)
        apply le_min
        · have a := le_max_right (repaired target lower upper k+(lower (k+1)-lower k))
                (min (target (k+1)) (repaired target lower upper k+(upper (k+1)-upper k)))
          rcases min_choice (target (k+1)) (repaired target lower upper k+(upper (k+1)-upper k)) with b|b <;> linarith
        · linarith

/-- Interval-wise slope violations of size e give an online clock with the
same uniform tracking error. Only bounds on prefixes ending at k are needed. -/
theorem tracking (target lower upper : ℕ → ℝ) (k : ℕ) {e : ℝ}
    (slow : ∀ i ≤ k, lower k-lower i ≤ target k-target i+e)
    (fast : ∀ i ≤ k, target k-target i-e ≤ upper k-upper i) :
    |repaired target lower upper k-target k| ≤ e := by
  obtain ⟨⟨i,hi,hu⟩,⟨j,hj,hl⟩⟩ := witnesses target lower upper k
  exact abs_le.mpr ⟨by linarith [fast j hj],by linarith [slow i hi]⟩

/-- On physical scale one the serial filler buys enough headroom to absorb
the prepared inventory, all fluid tolerance and one in-progress packet. -/
theorem hardCap {α τ main δ slack seed error packet actual fluid : ℝ}
    (width : 0 ≤ α) (m : 0 ≤ main) (scale : main ≤ 1-τ) (tiny : main ≤ 1)
    (tolerance : 0 ≤ slack*δ) (projected : fluid ≤ α+slack*δ)
    (bound : actual ≤ seed+main*fluid+error+packet)
    (room : seed+slack*δ+error+packet ≤ α*τ) : actual ≤ α := by
  have a := mul_le_mul_of_nonneg_left projected m
  have b := mul_le_mul_of_nonneg_right scale width
  have h := mul_le_mul_of_nonneg_right tiny tolerance
  nlinarith only [a,b,h,bound,room]

/-- Every residual potential with absolute size P gives an interval variance
bound from the root count and the two boundary inventory errors. -/
theorem varianceBand {w₁ w₂ t₁ t₂ root error rest₁ rest₂ : ℝ}
    (a : |rest₁| ≤ error) (b : |rest₂| ≤ error)
    (lower : (1-t₁)*root+rest₁-((1-t₂)*root+rest₂) ≤ w₂-w₁) :
    (t₂-t₁)*root-2*error ≤ w₂-w₁ := by
  nlinarith only [(abs_le.mp a).1,(abs_le.mp b).2,lower]

#print axioms increments
#print axioms tracking
#print axioms hardCap
#print axioms varianceBand
end QueryDiscount.WidthClockRepair
