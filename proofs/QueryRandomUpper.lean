import QueryAchieve

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z R : Type}

/- First sample one independent seed per block. The same chosen capped tree is used on every input. -/
open Classical in
theorem randomized_achieve (M : Model X Q Z) (U : Finset X) (unon : U.Nonempty)
    (S : Finset R) (p : R → ℝ) (pos : ∀ r, 0 ≤ p r) (norm : ∑ r ∈ S,p r = 1)
    (A : R → Tree Q Z) (correct : ∀ x ∈ U, ∀ r ∈ S,0 < p r → M.valid x ((A r).output M.test x) = true)
    (z : Z) {t : ℝ} (tpos : 0 ≤ t)
    (upper : ∀ x ∈ U, (∑ r ∈ S,p r * (A r).depth M.test x) < t) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ, ∃ T : (Fin n → R) → Tree (Fin n × Q) (Fin n → Z),
      (∀ r x,((T r).depth (copies M (Fin n)).test x : ℝ) ≤ t*n) ∧
      ∀ x ∈ blocks U n, 1-ρ^n ≤ ∑ r ∈ blocks S n,
        if (copies M (Fin n)).valid x ((T r).output (copies M (Fin n)).test x) then ∏ i,p (r i) else 0 := by
  classical
  let d (x : X) (r : R) : ℝ := (A r).depth M.test x
  let val (s : ℝ) (x : X) := ∑ r ∈ S,p r*Real.exp (s*(d x r-t))
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ),∀ x ∈ U,val s x < 1 :=
    (eventually_all_finset _).mpr (fun x hx => moment_small S p (d x) norm (upper x hx))
  obtain ⟨s,hs,sp⟩ := (small.and (show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin)).exists
  let ρ := U.sup' unon (val s)
  obtain ⟨x₀,h₀,e₀⟩ := U.exists_mem_eq_sup' unon (val s)
  refine ⟨ρ,?_,e₀.trans_lt (hs x₀ h₀),?_⟩
  · rw [show ρ = _ from e₀]
    exact sum_nonneg fun r _ => mul_nonneg (pos r) (Real.exp_nonneg _)
  intro n
  let C (r : Fin n → R) := separate n (fun i => A (r i))
  let B := ⌊t*n⌋₊
  let T (r : Fin n → R) := (C r).cut (fun _ => z) B
  refine ⟨T,fun r x => (Nat.cast_le.mpr (cut_depth _ _ _ _ _)).trans (Nat.floor_le (by positivity)),?_⟩
  intro x hx
  have tail := independent_tail n (fun _ => S) (fun _ => p) (fun i => d (x i)) (fun _ => pos) t sp.le
    (ρ:=ρ) (fun i => le_sup' (val s) (Fintype.mem_piFinset.mp hx i))
  let P (r : Fin n → R) := ∏ i,p (r i)
  have total : ∑ r ∈ blocks S n,P r = 1 := by
    rw [blocks,show (∑ r ∈ Fintype.piFinset (fun _ : Fin n => S),P r) =
        ∏ _i : Fin n,∑ r ∈ S,p r from (prod_univ_sum _ _).symm]
    simp [norm]
  have point (r : Fin n → R) (hr : r ∈ blocks S n) :
      P r ≤ (if t*n < ∑ i,d (x i) (r i) then P r else 0) +
        (if (copies M (Fin n)).valid x ((T r).output (copies M (Fin n)).test x) then P r else 0) := by
    have non : 0 ≤ P r := prod_nonneg (fun _ _ => pos _)
    by_cases deep : t*n < ∑ i,d (x i) (r i)
    · rw [if_pos deep];split <;> linarith
    rw [if_neg deep,zero_add]
    by_cases zero : P r = 0
    · simp [zero]
    have pr (i : Fin n) : 0 < p (r i) := lt_of_le_of_ne (pos _) (fun e =>
      zero (prod_eq_zero (mem_univ i) e.symm))
    have fit : (C r).depth (copies M (Fin n)).test x ≤ B := by
      apply Nat.le_floor
      rw [show (C r).depth (copies M (Fin n)).test x = _ from separate_depth M n _ x,Nat.cast_sum]
      exact le_of_not_gt deep
    have out := cut_output (copies M (Fin n)).test (fun _ => z) B (C r) x fit
    rw [show (C r).output (copies M (Fin n)).test x = _ from separate_output M n _ x] at out
    have good : (copies M (Fin n)).valid x ((T r).output (copies M (Fin n)).test x) = true := by
      rw [show (T r).output (copies M (Fin n)).test x = _ from out]
      simp only [copies,decide_eq_true_eq]
      exact fun i => correct _ (Fintype.mem_piFinset.mp hx i) _ (Fintype.mem_piFinset.mp hr i) (pr i)
    rw [if_pos good]
  have le := sum_le_sum point
  rw [total,sum_add_distrib] at le
  change (∑ r ∈ blocks S n,if t*n < ∑ i,d (x i) (r i) then P r else 0) ≤ ρ^n at tail
  change 1-ρ^n ≤ ∑ r ∈ blocks S n, if (copies M (Fin n)).valid x ((T r).output (copies M (Fin n)).test x) then P r else 0
  linarith

#print axioms randomized_achieve
end QueryDiscount
