import QueryBooleanLiftReplay
namespace QueryDiscount.BooleanLift
open Finset PairCertificate
open scoped BigOperators
noncomputable section

def rawSolver {n} (b : ℕ) (T : Program n) :=
  (simulate (fun _ => univ) (fun _ => ∅) T).cut (fun _ => 0) b
theorem loss_nonneg {n} (T : Program n) (x : Bits n) : 0≤loss T x := by unfold loss;split <;> norm_num

theorem compare {n} (T : Program n) (x : Raw n) (b : ℕ) (cap : T.depth probe (plant x)≤b+n) :
    wordLoss (rawSolver b T) x ≤loss T (plant x)+∑i,∑a,loss T (flip x i a) := by
  classical
  let S : SBox n := fun _ => univ
  let J : Keys n := fun _ => ∅
  let R := simulate S J T
  have H := simulate_ok T S J x (fun _ => mem_univ _)
  have no : 0≤∑i,∑a,loss T (flip x i a) := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => loss_nonneg ..))
  by_cases good : R.depth letterTest x≤b
  · have eq := (cut_output letterTest (fun _ => 0) b R x good).trans H.1
    change wordLoss (R.cut (fun _ => 0) b) x≤_
    simp only [wordLoss,eq,ite_true];exact add_nonneg (loss_nonneg ..) no
  · have alt := H.2.resolve_left (by
      have zero : num J=0 := by simp [num,J]
      change ¬(R.depth letterTest x+n≤T.depth probe (plant x)+num J);rw [zero];omega)
    obtain ⟨i,a,_,_,same⟩ := alt
    have tw : (fun k => (plant x k).2)≠(fun k => (flip x i a k).2) := by
      intro eq;have hi:=congrFun eq i;simp [plant,flip] at hi
    have clash : 1≤loss T (plant x)+loss T (flip x i a) := by
      unfold loss;split <;> split <;> simp_all
    have one := single_le_sum (s:=univ) (fun a _ => loss_nonneg T (flip x i a)) (mem_univ a)
    have all := single_le_sum (s:=univ) (fun i (_ : i∈univ) => sum_nonneg (s:=univ) (fun a _ => loss_nonneg T (flip x i a))) (mem_univ i)
    unfold wordLoss;split <;> linarith
#print axioms compare
end
end QueryDiscount.BooleanLift
