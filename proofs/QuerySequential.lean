import QueryCosts
import Mathlib.Algebra.BigOperators.Fin

namespace QueryDiscount
open Finset
open scoped BigOperators
variable {X Y Q R Z W : Type}

def Tree.substitute (f : Q → R) (k : Z → Tree R W) : Tree Q Z → Tree R W
  | .leaf z => k z
  | .ask q a b => .ask (f q) (a.substitute f k) (b.substitute f k)

theorem substitute_output (T : Tree Q Z) (f : Q → R) (k : Z → Tree R W) (u : Q → X → Bool)
    (v : R → Y → Bool) (x : X) (y : Y) (eq : ∀ q,v (f q) y = u q x) :
    (T.substitute f k).output v y = (k (T.output u x)).output v y := by
  induction T with
  | leaf _ => rfl
  | ask q a b ia ib => cases h : u q x <;> simp [Tree.substitute,Tree.output,eq,h,ia,ib]

theorem substitute_depth (T : Tree Q Z) (f : Q → R) (k : Z → Tree R W) (u : Q → X → Bool)
    (v : R → Y → Bool) (x : X) (y : Y) (eq : ∀ q,v (f q) y = u q x) :
    (T.substitute f k).depth v y = T.depth u x + (k (T.output u x)).depth v y := by
  induction T with
  | leaf _ => simp [Tree.substitute,Tree.depth,Tree.output]
  | ask q a b ia ib => cases h : u q x <;> simp [Tree.substitute,Tree.depth,Tree.output,eq,h,ia,ib] <;> omega

def separate : (n : ℕ) → (Fin n → Tree Q Z) → Tree (Fin n × Q) (Fin n → Z)
  | 0, _ => .leaf Fin.elim0
  | n+1, T => (T 0).substitute (fun q => (0,q)) fun z =>
      (separate n (fun i => T i.succ)).substitute (fun iq => (iq.1.succ,iq.2)) (fun v => .leaf (Fin.cons z v))

theorem separate_output (M : Model X Q Z) (n : ℕ) (T : Fin n → Tree Q Z) (x : Fin n → X) :
    (separate n T).output (copies M (Fin n)).test x = fun i => (T i).output M.test (x i) := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    unfold separate
    rw [substitute_output (T 0) (fun q => (0,q)) _ M.test (copies M (Fin (n+1))).test (x 0) x (fun _ => rfl)]
    rw [substitute_output (separate n (fun i => T i.succ)) (fun iq => (iq.1.succ,iq.2)) _ (copies M (Fin n)).test (copies M (Fin (n+1))).test (fun i => x i.succ) x (fun _ => rfl)]
    rw [ih]
    funext i
    refine Fin.cases ?_ (fun _ => ?_) i <;> rfl

theorem separate_depth (M : Model X Q Z) (n : ℕ) (T : Fin n → Tree Q Z) (x : Fin n → X) :
    (separate n T).depth (copies M (Fin n)).test x = ∑ i,(T i).depth M.test (x i) := by
  induction n with
  | zero => simp [separate,Tree.depth]
  | succ n ih =>
    unfold separate
    rw [substitute_depth (T 0) (fun q => (0,q)) _ M.test (copies M (Fin (n+1))).test (x 0) x (fun _ => rfl)]
    rw [substitute_depth (separate n (fun i => T i.succ)) (fun iq => (iq.1.succ,iq.2)) _ (copies M (Fin n)).test (copies M (Fin (n+1))).test (fun i => x i.succ) x (fun _ => rfl)]
    simp [Tree.depth,ih,Fin.sum_univ_succ]

theorem separate_score (M : Model X Q Z) (h : ℝ) (n : ℕ) (T : Fin n → Tree Q Z) (S : Fin n → Finset X) :
    score (copies M (Fin n)) h (Fintype.piFinset S) (separate n T) =
    ∏ i,score M h (S i) (T i) := by
  classical
  unfold score
  rw [prod_univ_sum]
  apply sum_congr rfl
  intro x _
  rw [separate_output,separate_depth]
  simp only [copies,decide_eq_true_eq]
  by_cases hv : ∀ i,M.valid (x i) ((T i).output M.test (x i)) = true
  · simp [hv,←prod_pow_eq_pow_sum,prod_mul_distrib]
  · obtain ⟨i,hi⟩ := not_forall.mp hv
    simp only [decide_eq_true_eq,hv,ite_false]
    exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

variable [Fintype Q] [Fintype Z] [Nonempty Z]
theorem tensor_attained (M : Model X Q Z) (h : ℝ) (U : Finset X) (n : ℕ) :
    ∃ T : Tree (Fin n × Q) (Fin n → Z),
      score (copies M (Fin n)) h (blocks U n) T = value M h U ^ n := by
  obtain ⟨A,_,ea⟩ := value_eq M h U
  refine ⟨separate n (fun _ => A),?_⟩
  rw [blocks,separate_score,←ea,prod_const,card_univ,Fintype.card_fin]

#print axioms separate_depth
#print axioms tensor_attained
end QueryDiscount
