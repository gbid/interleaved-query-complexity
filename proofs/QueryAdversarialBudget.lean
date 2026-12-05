import QueryDiscountGame

namespace QueryDiscount
open Finset
open scoped BigOperators
variable {X Q Z : Type}
def guaranteedBudget (M : Model X Q Z) (k : ℕ) : Set ℝ :=
  {u | ∃ A : Lottery Q Z,(∀ r ∈ A.coins,∀ x,(A.policy r).depth M.test x ≤ k) ∧
    ∀ x,u≤A.mean (successAt M x)}

theorem budget_nonempty (M : Model X Q Z) [Nonempty Z] (k : ℕ) :
    0 ∈ guaranteedBudget M k := by
  let A : Lottery Q Z := ⟨Unit,univ,fun _ => 1,by simp,by simp,fun _ => .leaf (Classical.choice ‹Nonempty Z›)⟩
  refine ⟨A, fun _ _ _ => Nat.zero_le _,?_⟩
  intro x;apply sum_nonneg;intro r _
  unfold successAt;split <;> simp [A]

theorem budget_ceiling (M : Model X Q Z) (k : ℕ) [Nonempty X] : BddAbove (guaranteedBudget M k) := by
  refine ⟨1,?_⟩;intro u mem;obtain ⟨A,_,good⟩ := mem
  let x := Classical.choice ‹Nonempty X›
  exact (good x).trans ((A.mono _ _ (by intro r _;unfold successAt;split <;> norm_num : ∀ r ∈ A.coins,successAt M x (A.policy r) ≤ 1)).trans_eq (A.mean_const 1))

theorem zero_game_budget (M : Model X Q Z) [Nonempty Z] :
    guaranteedBudget M 0 = guaranteedDiscount M 0 := by
  ext u;constructor
  · intro mem;obtain ⟨A,bd,h⟩ := mem
    refine ⟨A,?_⟩;intro x
    apply (h x).trans;apply A.mono;intro r hr
    simp [successAt,discountedAt,Nat.eq_zero_of_le_zero (bd r hr x)]
  · intro mem;obtain ⟨A,h⟩ := mem
    let fallback := Classical.choice ‹Nonempty Z›
    let B : Lottery Q Z := { A with policy := fun r => (A.policy r).cut fallback 0 }
    refine ⟨B,fun r _ x => cut_depth M.test _ _ _ _,?_⟩
    intro x;apply (h x).trans
    apply sum_le_sum;intro r _
    apply mul_le_mul_of_nonneg_left _ (A.nonneg r)
    cases e : A.policy r with
    | leaf z => simp [B,e,successAt,discountedAt,Tree.depth,Tree.cut]
    | ask q l r => simp only [B,e,Tree.cut,successAt,discountedAt,Tree.depth]
                   split <;> split <;> simp <;> split <;> norm_num

variable [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
theorem adversarial_zero_budget (M : Model X Q Z) (n : ℕ) :
    sSup (guaranteedBudget (copies M (Fin n)) 0) = (sSup (guaranteedBudget M 0))^n := by
  rw [zero_game_budget,zero_game_budget];exact adversarial_tensor M le_rfl zero_le_one n

theorem adversarial_budget_upper (M : Model X Q Z) {t s : ℝ} (tp : 0≤t) (sp : 0≤s) (n : ℕ) :
    sSup (guaranteedBudget (copies M (Fin n)) ⌊t*n⌋₊) ≤
      (Real.exp (s*t)*sSup (guaranteedDiscount M (Real.exp (-s))))^n := by
  let N := copies M (Fin n)
  let h := Real.exp (-s)
  have hp : 0≤h := (Real.exp_pos _).le
  have sm : h≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr sp)
  apply csSup_le ⟨_,budget_nonempty _ _⟩
  intro u mem;obtain ⟨A,bd,good⟩ := mem
  let f := Real.exp (-s*(t*n))
  have memD : f*u ∈ guaranteedDiscount N h := by
    refine ⟨A,?_⟩;intro x
    apply (mul_le_mul_of_nonneg_left (good x) (Real.exp_nonneg _)).trans
    unfold Lottery.mean;rw [mul_sum]
    apply sum_le_sum;intro r hr
    rw [mul_left_comm];apply mul_le_mul_of_nonneg_left _ (A.nonneg r)
    unfold successAt discountedAt;split
    · simp only [mul_one,h,←Real.exp_nat_mul];apply Real.exp_le_exp.mpr
      have le := (Nat.cast_le.mpr (bd r hr x) : ((A.policy r).depth N.test x:ℝ) ≤ (⌊t*n⌋₊:ℝ)).trans (Nat.floor_le (mul_nonneg tp (Nat.cast_nonneg _)))
      nlinarith [mul_le_mul_of_nonneg_left le sp]
    · simp
  have top : BddAbove (guaranteedDiscount N h) := by
    refine ⟨1,?_⟩;intro b mb;obtain ⟨P,pr⟩ := mb
    let x := Classical.choice (inferInstance : Nonempty (Fin n→X))
    exact (pr x).trans ((P.mono _ _ (fun r _ => by unfold discountedAt;split <;> simp [pow_le_one₀ hp sm] : ∀ r ∈ P.coins,discountedAt N h x (P.policy r) ≤ 1)).trans_eq (P.mean_const 1))
  have hi := le_csSup top memD
  rw [show sSup (guaranteedDiscount N h) = _ from adversarial_tensor M hp sm n] at hi
  have fp : 0<f := Real.exp_pos _
  apply le_of_mul_le_mul_left _ fp
  rw [mul_pow,←mul_assoc]
  have cancel : f*Real.exp (s*t)^n=1 := by
    dsimp [f];rw [←Real.exp_nat_mul,←Real.exp_add];convert Real.exp_zero using 2;ring
  rwa [cancel,one_mul]

#print axioms adversarial_zero_budget
#print axioms adversarial_budget_upper
end QueryDiscount
