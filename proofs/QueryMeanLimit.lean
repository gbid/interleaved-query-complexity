import QueryLottery

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type}

theorem lottery_charge (M : Model X Q Z) (U : Finset X) (A : Lottery Q Z) {b κ : ℝ} (pos : 0 ≤ b)
    (tail : ∀ T : Tree Q Z,fastMass M U T b ≤ κ) :
    b*(A.mean (successMass M U)-κ) ≤ A.mean (expected M U) := by
  calc
    _ = A.mean (fun T => b*(successMass M U T-κ)) := by
      unfold Lottery.mean
      simp only [mul_sub,sum_sub_distrib,←sum_mul,A.normalized,one_mul,mul_sum]
      congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring
    _ ≤ _ := A.mono _ _ fun r _ =>
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (tail _) _) pos).trans (cost_charge _ _ _ pos)

theorem expected_nonnegative (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) : 0 ≤ expected M U T :=
  sum_nonneg (fun x _ => mul_nonneg (M.nonneg x) (Nat.cast_nonneg _))

theorem feasibleExpected_nonnegative (M : Model X Q Z) (U : Finset X) (ε : ℝ) (n : ℕ) {c : ℝ}
    (hc : c ∈ feasibleExpected M U ε n) : 0 ≤ c := by
  obtain ⟨A,_,rfl⟩ := hc
  exact sum_nonneg fun r _ => mul_nonneg (A.nonneg r) (expected_nonnegative _ _ _)

variable [Fintype Q] [Fintype Z] [Nonempty Z]
theorem distributional_expected_limit (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    {ε : ℝ} (ep : 0 ≤ ε) (el : ε < 1) (A : Tree Q Z) (good : exactOn M U A)
    (opt : ∀ T : Tree Q Z, exactOn M U T → expected M U A ≤ expected M U T) :
    Tendsto (fun n : ℕ => sInf (feasibleExpected M U ε n) / (n:ℝ)) atTop (𝓝 ((1-ε)*expected M U A)) := by
  classical
  let L := expected M U A
  have epow : 0 < 1-ε := by linarith
  have pos : ∀ᶠ n : ℕ in atTop,0<(n:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n h;exact_mod_cast h
  have hu (n : ℕ) : (1-ε)*(n*L) ∈ feasibleExpected M U ε n :=
    lottery_upper _ _ norm ep el.le A good (Classical.choice ‹Nonempty Z›) n
  apply tendsto_order.mpr
  constructor
  · intro a ha
    by_cases neg : a<0
    · filter_upwards [pos] with n hn
      exact neg.trans_le (div_nonneg (le_csInf ⟨_,hu n⟩ (fun c hc => feasibleExpected_nonnegative _ _ _ _ hc)) hn.le)
    have lt : a/(1-ε)<L := (div_lt_iff₀ epow).mpr (by simpa [L,mul_comm] using ha)
    obtain ⟨t,ta,tl⟩ := exists_between lt
    have tp : 0 ≤ t := (div_nonneg (le_of_not_gt neg) epow.le).trans ta.le
    obtain ⟨ρ,p,s,h⟩ := strong_converse M U norm t (fun T ex => tl.trans_le (opt T ex))
    have conv : Tendsto (fun n : ℕ => t*((1-ε)-ρ^n)) atTop (𝓝 (t*(1-ε))) := by
      simpa using (tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one p s)).const_mul t
    have alto : a < t*(1-ε) := (div_lt_iff₀ epow).mp ta
    filter_upwards [conv.eventually_const_lt alto,pos] with n hn np
    apply hn.trans_le
    apply (le_div_iff₀ np).mpr
    apply le_csInf ⟨_,hu n⟩
    intro c hc
    obtain ⟨B,hb,rfl⟩ := hc
    have le := lottery_charge (copies M (Fin n)) (blocks U n) B (b:=t*n) (κ:=ρ^n) (by positivity) (h n)
    have small := mul_le_mul_of_nonneg_left (sub_le_sub_right hb (ρ^n)) (mul_nonneg tp np.le)
    linarith
  · intro a ha
    filter_upwards [pos] with n hn
    apply lt_of_le_of_lt _ ha
    apply (div_le_iff₀ hn).mpr
    have best := csInf_le (show BddBelow (feasibleExpected M U ε n) from
      ⟨0,fun c hc => feasibleExpected_nonnegative _ _ _ _ hc⟩) (hu n)
    convert best using 1;ring

#print axioms distributional_expected_limit
end QueryDiscount
