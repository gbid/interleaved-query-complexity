import QueryBooleanLiftKnown
import QueryBooleanLiftBound
namespace QueryDiscount.BooleanLift
open Finset PairCertificate
open scoped BigOperators
noncomputable section

def pull {n} (b : ℕ) (A : Lottery (Fin n×Q) (Fin n→Bool)) :
    Lottery (Fin n×Fin 4) (Fin n→Fin 3) :=
  ⟨A.Coin,A.coins,A.prob,A.nonneg,A.normalized,fun i => rawSolver b (A.policy i)⟩
theorem pull_cap {n} (b : ℕ) (A : Lottery (Fin n×Q) (Fin n→Bool)) :
    ∀i∈(pull b A).coins,∀x,((pull b A).policy i).depth letterTest x≤b :=
  fun _ _ _ => cut_depth ..

theorem pull_worst {n} (b : ℕ) (A : Lottery (Fin n×Q) (Fin n→Bool))
    (cap : ∀i∈A.coins,∀v,(A.policy i).depth probe v≤b+n) (x : Raw n) :
    ∃v : Bits n,(pull b A).mean (fun T => wordLoss T x)≤
      (4*n+1:ℝ)*A.mean (fun T => loss T v) := by
  classical
  have H := A.mono (fun T => wordLoss (rawSolver b T) x)
    (fun T => loss T (plant x)+∑i,∑a,loss T (flip x i a))
    (fun r hr => compare (A.policy r) x b (cap r hr _))
  have swap : A.mean (fun T => loss T (plant x)+∑i,∑a,loss T (flip x i a))=
      A.mean (fun T => loss T (plant x))+∑i,∑a,A.mean (fun T => loss T (flip x i a)) := by
    unfold Lottery.mean;simp_rw [mul_add,mul_sum,sum_add_distrib]
    congr 1;rw [sum_comm];apply sum_congr rfl;intro i _;rw [sum_comm]
  obtain ⟨v,hv,eq⟩:= (univ:Finset (Bits n)).exists_mem_eq_sup' univ_nonempty (fun v => A.mean (fun T => loss T v))
  let M := A.mean (fun T => loss T v)
  have bd (w : Bits n) : A.mean (fun T => loss T w)≤M := by
    dsimp [M];rw [←eq];exact le_sup' (fun w : Bits n => A.mean (fun T => loss T w)) (mem_univ w)
  refine ⟨v,H.trans (swap.le.trans ?_)⟩
  have dom := add_le_add (bd (plant x)) (sum_le_sum (s:=univ) (fun i _ =>
    sum_le_sum (s:=univ) (fun a _ => bd (flip x i a))))
  apply dom.trans_eq
  simp [M];ring

theorem worst_boolean :
    ∃N:ℕ,∀n≥N,∀A : Lottery (Fin n×Q) (Fin n→Bool),
      (∀i∈A.coins,∀v,(A.policy i).depth probe v≤⌊(14931/5000:ℝ)*n⌋₊) →
      ∃v : Bits n,(319/80000:ℝ)*Real.exp (-(9761/200000:ℝ)*n)≤
        (4*n+1:ℝ)*A.mean (fun T => loss T v) := by
  obtain ⟨N,H⟩ := worst_words
  refine ⟨N,?_⟩
  intro n hn A cap
  let b := ⌊(9931/5000:ℝ)*n⌋₊
  obtain ⟨x,hx⟩ := H n hn (pull b A) (pull_cap b A)
  have eq : ⌊(14931/5000:ℝ)*n⌋₊=b+n := by
    rw [show (14931/5000:ℝ)*n=(9931/5000:ℝ)*n+n by ring,Nat.floor_add_natCast (by positivity)]
  obtain ⟨v,hv⟩ := pull_worst b A (fun r hr v => eq ▸ cap r hr v) x
  exact ⟨v,hx.trans hv⟩
#print axioms pull_worst
#print axioms worst_boolean
end
end QueryDiscount.BooleanLift
