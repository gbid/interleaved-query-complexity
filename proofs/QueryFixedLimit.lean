import QueryAchieve

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type}

theorem depth_limit_of_rates (K : ℕ → Set ℕ) (L : ℝ)
    (below : ∀ t < L, ∀ᶠ n : ℕ in atTop, ∀ k ∈ K n, t*n < k)
    (above : ∀ t > L, ∀ᶠ n : ℕ in atTop, ∃ k ∈ K n, (k:ℝ) ≤ t*n) :
    Tendsto (fun n : ℕ => (sInf (K n) : ℕ) / (n:ℝ)) atTop (𝓝 L) := by
  have pos : ∀ᶠ n : ℕ in atTop,0<(n:ℝ) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n h;exact_mod_cast h
  apply tendsto_order.mpr
  constructor
  · intro a ha
    filter_upwards [below a ha,above (L+1) (by linarith),pos] with n hl hu hn
    obtain ⟨k,hk,_⟩ := hu
    exact (lt_div_iff₀ hn).mpr (hl _ (Nat.sInf_mem ⟨k,hk⟩))
  · intro a ha
    obtain ⟨t,ht,hta⟩ := exists_between ha
    filter_upwards [above t ht,pos] with n hu hn
    obtain ⟨k,hk,hb⟩ := hu
    have least : (sInf (K n):ℕ) ≤ k := Nat.sInf_le hk
    exact (div_le_iff₀ hn).mpr ((Nat.cast_le.mpr least).trans hb) |>.trans_lt hta

def feasibleDepth (M : Model X Q Z) (U : Finset X) (ε : ℝ) (n : ℕ) : Set ℕ :=
  {k | ∃ T : Tree (Fin n × Q) (Fin n → Z),
    (∀ x ∈ blocks U n, T.depth (copies M (Fin n)).test x ≤ k) ∧
    1-ε ≤ successMass (copies M (Fin n)) (blocks U n) T}

variable [Fintype Q] [Fintype Z] [Nonempty Z]

theorem distributional_depth_limit (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    {ε : ℝ} (ep : 0 < ε) (el : ε < 1) (A : Tree Q Z) (good : exactOn M U A)
    (opt : ∀ T : Tree Q Z, exactOn M U T → expected M U A ≤ expected M U T) :
    Tendsto (fun n : ℕ => (sInf (feasibleDepth M U ε n) : ℕ) / (n:ℝ)) atTop (𝓝 (expected M U A)) := by
  classical
  apply depth_limit_of_rates
  · intro t ht
    obtain ⟨ρ,p,s,h⟩ := strong_converse M U norm t (fun T ex => ht.trans_le (opt T ex))
    have ev := (tendsto_pow_atTop_nhds_zero_of_lt_one p s).eventually_lt_const (show 0<1-ε by linarith)
    filter_upwards [ev] with n he
    intro k hk;obtain ⟨T,bd,succ⟩ := hk
    by_contra! less
    have le := h n T
    change fastMass (copies M (Fin n)) (blocks U n) T (t*n) ≤ ρ^n at le
    rw [←capped _ _ T _ (fun x hx => (Nat.cast_le.mpr (bd x hx)).trans less)] at le
    linarith
  · intro t ht
    have non : 0 ≤ expected M U A := sum_nonneg (fun x _ => mul_nonneg (M.nonneg x) (Nat.cast_nonneg _))
    obtain ⟨ρ,p,s,h⟩ := distributional_achieve M U norm A good (Classical.choice ‹Nonempty Z›)
      (non.trans ht.le) ht
    have ev := (tendsto_pow_atTop_nhds_zero_of_lt_one p s).eventually_lt_const ep
    filter_upwards [ev] with n he
    obtain ⟨T,bd,succ⟩ := h n
    refine ⟨⌊t*n⌋₊,⟨T,fun x _ => Nat.le_floor (bd x),by linarith⟩,Nat.floor_le ?_⟩
    exact mul_nonneg (non.trans ht.le) (Nat.cast_nonneg _)

#print axioms distributional_depth_limit
end QueryDiscount
