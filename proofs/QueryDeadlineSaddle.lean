import QueryDeadlineCosts
import QueryDeadlineSmooth
namespace QueryDiscount.Deadline
open Finset Cert
open scoped BigOperators
variable {X Q Z R : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z] [Fintype R]
theorem scanner (M : Model X Q Z) (A : R→Tree Q Z) (exactA : ∀r,globalExact M (A r))
    (w : R→ℝ) (nn : ∀r,0≤w r) (norm : ∑r,w r=1)
    (h : ℕ→ℝ) (hn : ∀j,0≤jump h j) (fast : ∀x b,h b≤cdf w (fun r => (A r).depth M.test x) b)
    (n b : ℕ) : Cert.err (copies M (Fin n)) b≤1-power h n b := by
  classical
  let L := copies M (Fin n)
  let z : Z := Classical.choice ‹Nonempty Z›
  let C (s : Fin n→R) := separate n (fun i => A (s i))
  let T (s : Fin n→R) := (C s).cut (fun _ => z) b
  let wallet (s : Fin n→R) := ∏i,w (s i)
  have sw : (∑s,wallet s)=1 := by unfold wallet;rw [←Fintype.prod_sum];simp [norm]
  let B : Lottery (Fin n×Q) (Fin n→Z) := ⟨Fin n→R,univ,wallet,fun s => prod_nonneg (fun i _ => nn (s i)),sw,T⟩
  have fit (s : Fin n→R) (x : Fin n→X) (bd : (∑i,(A (s i)).depth M.test (x i))≤b) :
      successAt L x (T s)=1 := by
    have d : (C s).depth L.test x≤b := (separate_depth M n _ x).trans_le bd
    have output := cut_output L.test (fun _ => z) b (C s) x d
    rw [show (C s).output L.test x=_ from separate_output M n _ x] at output
    have g : L.valid x ((T s).output L.test x)=true := by
      rw [show (T s).output L.test x=_ from output];simp only [L,copies,decide_eq_true_eq];exact fun i => exactA (s i) (x i)
    simp [successAt,g]
  have low : power h n b∈guaranteedBudget L b := by
    refine ⟨B,fun _ _ _ => cut_depth _ _ _ _ _,?_⟩
    intro x
    let c (i : Fin n) (r : R) := (A r).depth M.test (x i)
    apply (cost_compare h hn w nn c (fun i => fast (x i)) b).trans
    unfold totalCost cdf Lottery.mean
    change (∑s : Fin n→R,if (∑i,c i (s i))≤b then wallet s else 0)≤∑s,wallet s*successAt L x (T s)
    apply sum_le_sum;intro s _
    split
    · rename_i bd;rw [fit s x bd,mul_one]
    · apply mul_nonneg (prod_nonneg (fun i _ => nn (s i)));unfold successAt;split <;> norm_num
  exact sub_le_sub_left (le_csSup (budget_ceiling L b) low) 1
theorem saddle (M : Model X Q Z) (p q : Law X) (A : R→Tree Q Z) (exactA : ∀r,globalExact M (A r))
    (w : R→ℝ) (nn : ∀r,0≤w r) (norm : ∑r,w r=1)
    (fast : ∀x b,certified (LModel M p) 1 b≤cdf w (fun r => (A r).depth M.test x) b)
    {a m t : ℝ} (ap : 0≤a) (dom : ∀x,a*p.p x≤q.p x) (mp : 0≤m) (floor : ∀x,m≤q.p x)
    (tp : 0≤t) (n) :
    let B := 1-power (certified (LModel M p) 1) n ⌊t*n⌋₊
    m*(a^n*B) ≤ iidErr M q t n ∧ Ew M t n≤B := by
  intro B
  refine ⟨robust_lower M p q ap dom mp floor tp n,scanner M A exactA w nn norm _ ?_ fast n _⟩
  intro k;rw [show certified (LModel M p) 1=F (LModel M p) (fun _ : Fin 1 => (univ:Finset X)) from funext (curve_eq _ p.norm 1)]
  exact atoms _ _ _
#print axioms saddle
end QueryDiscount.Deadline
