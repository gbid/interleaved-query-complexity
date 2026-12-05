import QuerySequential
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type}

def Tree.cut (z : Z) : ℕ → Tree Q Z → Tree Q Z
  | _, .leaf w => .leaf w
  | 0, .ask _ _ _ => .leaf z
  | k+1, .ask q a b => .ask q (a.cut z k) (b.cut z k)

theorem cut_depth (u : Q → X → Bool) (z : Z) (k : ℕ) (T : Tree Q Z) (x : X) :
    (T.cut z k).depth u x ≤ k := by
  induction k generalizing T with
  | zero => cases T <;> simp [Tree.cut,Tree.depth]
  | succ k ih => cases T with
    | leaf _ => simp [Tree.cut,Tree.depth]
    | ask q a b => cases h : u q x <;> simp [Tree.cut,Tree.depth,h,ih]

theorem cut_output (u : Q → X → Bool) (z : Z) (k : ℕ) (T : Tree Q Z) (x : X)
    (fits : T.depth u x ≤ k) : (T.cut z k).output u x = T.output u x := by
  induction k generalizing T with
  | zero => cases T with
    | leaf _ => rfl
    | ask q a b => simp [Tree.depth] at fits
  | succ k ih => cases T with
    | leaf _ => rfl
    | ask q a b =>
      cases h : u q x <;> simp [Tree.depth,h] at fits <;> simp [Tree.cut,Tree.output,h,ih _ fits]

theorem moment_small {D : Type} (S : Finset D) (p d : D → ℝ)
    (norm : ∑ x ∈ S,p x = 1) {t : ℝ} (low : ∑ x ∈ S,p x*d x < t) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), (∑ x ∈ S,p x * Real.exp (s*(d x-t))) < 1 := by
  let f (s : ℝ) := ∑ x ∈ S,p x * Real.exp (s*(d x-t))
  have der : HasDerivAt f (∑ x ∈ S,p x*(d x-t)) 0 := by
    apply HasDerivAt.fun_sum
    intro x _
    simpa using ((((hasDerivAt_id (0:ℝ)).mul_const (d x-t)).exp).const_mul (p x))
  have neg : (∑ x ∈ S,p x*(d x-t)) < 0 := by
    simp_rw [mul_sub,sum_sub_distrib,←sum_mul,norm,one_mul];linarith
  have zero : f 0 = 1 := by simp [f,norm]
  filter_upwards [der.tendsto_slope_zero_right.eventually_lt_const neg,
    (show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin)] with s hs hp
  simp only [zero_add,smul_eq_mul,zero] at hs
  have hn := (mul_neg_iff.mp hs).resolve_right (by intro h; linarith [inv_pos.mpr hp,h.1])
  change f s < 1
  linarith [hn.2]

open Classical in
theorem independent_tail {D : Type} (n : ℕ) (S : Fin n → Finset D) (p d : Fin n → D → ℝ)
    (pos : ∀ i x,0 ≤ p i x) (t : ℝ) {s ρ : ℝ} (sp : 0 ≤ s)
    (bound : ∀ i, ∑ x ∈ S i, p i x*Real.exp (s*(d i x-t)) ≤ ρ) :
    (∑ x ∈ Fintype.piFinset S,
      if t*n < ∑ i,d i (x i) then ∏ i,p i (x i) else 0) ≤ ρ^n := by
  classical
  calc
    _ ≤ ∑ x ∈ Fintype.piFinset S, ∏ i,p i (x i)*Real.exp (s*(d i (x i)-t)) := by
      apply sum_le_sum;intro x _
      rw [prod_mul_distrib,←Real.exp_sum]
      split
      · rename_i h
        have exponent : 0 ≤ ∑ i,s*(d i (x i)-t) := by
          rw [←mul_sum,sum_sub_distrib];simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
          exact mul_nonneg sp (by linarith)
        exact le_mul_of_one_le_right (prod_nonneg fun i _ => pos i _) (Real.one_le_exp exponent)
      · exact mul_nonneg (prod_nonneg fun i _ => pos i _) (Real.exp_nonneg _)
    _ = ∏ i, ∑ x ∈ S i,p i x*Real.exp (s*(d i x-t)) := (prod_univ_sum S (fun i x => p i x*Real.exp (s*(d i x-t)))).symm
    _ ≤ ∏ _i : Fin n,ρ := prod_le_prod₀ (fun i _ => sum_nonneg fun x _ => mul_nonneg (pos i x) (Real.exp_nonneg _)) (fun i _ => bound i)
    _ = _ := by simp

theorem distributional_achieve (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    (A : Tree Q Z) (correct : exactOn M U A) (z : Z) {t : ℝ} (tpos : 0 ≤ t)
    (upper : expected M U A < t) :
    ∃ ρ : ℝ, 0 ≤ ρ ∧ ρ < 1 ∧ ∀ n : ℕ, ∃ T : Tree (Fin n × Q) (Fin n → Z),
      (∀ x,(T.depth (copies M (Fin n)).test x : ℝ) ≤ t*n) ∧
      1-ρ^n ≤ successMass (copies M (Fin n)) (blocks U n) T := by
  classical
  let d (x : X) : ℝ := A.depth M.test x
  have small := moment_small U M.mass d norm upper
  obtain ⟨s,hs,sp⟩ := (small.and (show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin)).exists
  let ρ := ∑ x ∈ U,M.mass x*Real.exp (s*(d x-t))
  refine ⟨ρ,sum_nonneg (fun x _ => mul_nonneg (M.nonneg x) (Real.exp_nonneg _)),hs,?_⟩
  intro n
  let C := separate n (fun _ => A)
  let B := ⌊t*n⌋₊
  let T := C.cut (fun _ => z) B
  refine ⟨T,fun x => (Nat.cast_le.mpr (cut_depth _ _ _ _ _)).trans (Nat.floor_le (by positivity)),?_⟩
  have tail := independent_tail n (fun _ => U) (fun _ => M.mass) (fun _ => d) (fun _ => M.nonneg)
    t sp.le (ρ:=ρ) (fun _ => le_rfl)
  let P (x : Fin n → X) := ∏ i, M.mass (x i)
  have total : ∑ x ∈ blocks U n,P x = 1 := by
    rw [blocks,show (∑ x ∈ Fintype.piFinset (fun _ : Fin n => U),P x) =
        ∏ _i : Fin n,∑ x ∈ U,M.mass x from (prod_univ_sum _ _).symm]
    simp [norm]
  have point (x : Fin n → X) (hx : x ∈ blocks U n) :
      P x ≤ (if t*n < ∑ i,d (x i) then P x else 0) + accepted (copies M (Fin n)) T x := by
    have non : 0 ≤ P x := prod_nonneg (fun _ _ => M.nonneg _)
    by_cases deep : t*n < ∑ i,d (x i)
    · rw [if_pos deep];unfold accepted;split <;> simp [Model.nonneg]
    rw [if_neg deep,zero_add]
    by_cases zero : P x = 0
    · rw [zero];unfold accepted; split <;> simp [Model.nonneg]
    have px (i : Fin n) : 0 < M.mass (x i) := lt_of_le_of_ne (M.nonneg _) (fun e =>
      zero (prod_eq_zero (mem_univ i) e.symm))
    have fit : C.depth (copies M (Fin n)).test x ≤ B := by
      apply Nat.le_floor
      rw [show C.depth (copies M (Fin n)).test x = _ from separate_depth M n _ x,Nat.cast_sum]
      exact le_of_not_gt deep
    have out := cut_output (copies M (Fin n)).test (fun _ => z) B C x fit
    rw [show C.output (copies M (Fin n)).test x = _ from separate_output M n _ x] at out
    have good : (copies M (Fin n)).valid x (T.output (copies M (Fin n)).test x) = true := by
      rw [show T.output (copies M (Fin n)).test x = _ from out]
      simp only [copies,decide_eq_true_eq]
      exact fun i => correct _ (Fintype.mem_piFinset.mp hx i) (px i)
    unfold accepted;rw [if_pos good];exact le_rfl
  have le := sum_le_sum point
  rw [total,sum_add_distrib] at le
  change _ ≤ successMass _ _ _
  unfold successMass
  change (∑ x ∈ blocks U n,if t*n < ∑ i,d (x i) then P x else 0) ≤ ρ^n at tail
  linarith

#print axioms independent_tail
#print axioms distributional_achieve
end QueryDiscount
