import QueryDeadlinePhysical
import QueryReliabilityGame
namespace QueryDiscount.Deadline
open Finset Cert
open scoped BigOperators
variable {R : Type} [Fintype R]
def cdf (w : R→ℝ) (cost : R→ℕ) (b : ℕ) := ∑r,if cost r≤b then w r else 0
theorem cost_jump (w : R→ℝ) (c : R→ℕ) (j : ℕ) :
    jump (cdf w c) j=∑r,if c r=j then w r else 0 := by
  cases j with
  | zero => simp [cdf,jump]
  | succ k =>
    rw [jump,cdf,cdf,←sum_sub_distrib];apply sum_congr rfl;intro r _
    by_cases small : c r≤k
    · simp [small,small.trans (Nat.le_succ k),show c r≠k+1 by omega]
    · by_cases eq : c r=k+1
      · simp [small,eq]
      · simp [small,eq,show ¬c r≤k+1 by omega]
theorem cost_atoms (w : R→ℝ) (nn : ∀r,0≤w r) (c : R→ℕ) (j) : 0≤jump (cdf w c) j := by
  rw [cost_jump];apply sum_nonneg;intro i _;split <;> first | exact nn _ | exact le_rfl
theorem expectation (f : ℕ→ℝ) (w : R→ℝ) (c : R→ℕ) (b) :
    conv f (cdf w c) b=∑r,if c r≤b then w r*f (b-c r) else 0 := by
  rw [sum_jumps];simp_rw [cost_jump,mul_sum];rw [sum_comm]
  apply sum_congr rfl;intro r _
  simp [mul_ite,eq_comm,mul_comm,Finset.sum_ite_eq']
def totalCost {n} (w : R→ℝ) (c : Fin n→R→ℕ) (b) :=
  cdf (fun s : Fin n→R => ∏i,w (s i)) (fun s => ∑i,c i (s i)) b
theorem cost_step {n} (w : R→ℝ) (c : Fin (n+1)→R→ℕ) (b) :
    totalCost w c b=conv (totalCost w (fun i => c i.succ)) (cdf w (c 0)) b := by
  classical
  rw [expectation]
  let g (s : Fin (n+1)→R) := if (∑i,c i (s i))≤b then ∏i,w (s i) else 0
  change (∑s,g s)=_
  rw [←Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => R)) g,Fintype.sum_prod_type]
  apply sum_congr rfl;intro r _
  by_cases small : c 0 r≤b
  · rw [if_pos small,totalCost,cdf,mul_sum]
    apply sum_congr rfl;intro s _
    unfold g
    simp only [Fin.sum_univ_succ,Fin.prod_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ,mul_ite,mul_zero]
    simp only [show (c 0 r+(∑i,c i.succ (s i))≤b)↔(∑i,c i.succ (s i))≤b-c 0 r by omega]
  · rw [if_neg small];apply sum_eq_zero;intro s _
    unfold g;rw [if_neg]
    simp only [Fin.sum_univ_succ,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ];omega
theorem total_jumps {n} (w : R→ℝ) (nn : ∀r,0≤w r) (c : Fin n→R→ℕ) (b) : 0≤jump (totalCost w c) b :=
  cost_atoms _ (fun s => prod_nonneg (fun i _ => nn (s i))) _ _
theorem cost_compare (h : ℕ→ℝ) (hn : ∀k,0≤jump h k) {n} (w : R→ℝ) (nn : ∀r,0≤w r) (c : Fin n→R→ℕ)
    (dom : ∀i b,h b≤cdf w (c i) b) (b) : power h n b≤totalCost w c b := by
  induction n generalizing b with
  | zero => simp [totalCost,power,cdf]
  | succ n ih =>
    rw [power,cost_step]
    apply (le_left hn (ih (fun i => c i.succ) (fun i => dom i.succ)) b).trans
    rw [comm (totalCost w _),comm (totalCost w _)]
    exact le_left (total_jumps w nn _) (dom 0) b
#print axioms cost_compare
end QueryDiscount.Deadline
