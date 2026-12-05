import QueryFixedLimit

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type}

structure Lottery (Q Z : Type) where
  Coin : Type
  coins : Finset Coin
  prob : Coin → ℝ
  nonneg : ∀ r,0 ≤ prob r
  normalized : ∑ r ∈ coins,prob r = 1
  policy : Coin → Tree Q Z

def Lottery.mean (A : Lottery Q Z) (f : Tree Q Z → ℝ) :=
  ∑ r ∈ A.coins,A.prob r*f (A.policy r)

theorem Lottery.mean_const (A : Lottery Q Z) (a : ℝ) : A.mean (fun _ => a) = a := by
  simp [Lottery.mean,←sum_mul,A.normalized]

theorem Lottery.mono (A : Lottery Q Z) (f g : Tree Q Z → ℝ)
    (le : ∀ r ∈ A.coins,f (A.policy r) ≤ g (A.policy r)) : A.mean f ≤ A.mean g :=
  sum_le_sum (fun r hr => mul_le_mul_of_nonneg_left (le r hr) (A.nonneg r))

theorem success_exact (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    (A : Tree Q Z) (good : exactOn M U A) : score M 1 U A = 1 := by
  rw [←norm];apply sum_congr rfl;intro x hx
  rcases (M.nonneg x).eq_or_lt with e|h
  · simp [e.symm]
  · simp [good x hx h,norm]

theorem iid_marginal (U : Finset X) (p g : X → ℝ) (norm : ∑ x ∈ U,p x = 1) (n : ℕ) (j : Fin n) :
    (∑ x ∈ blocks U n,(∏ i,p (x i))*g (x j)) = ∑ x ∈ U,p x*g x := by
  classical
  let f (i : Fin n) (x : X) := p x * if j=i then g x else 1
  calc
    _ = ∑ x ∈ blocks U n,∏ i,f i (x i) := by
      apply sum_congr rfl;intro x _
      simp only [f,prod_mul_distrib,Fintype.prod_ite_eq]
    _ = ∏ i,∑ x ∈ U,f i x := (prod_univ_sum (fun _ : Fin n => U) f).symm
    _ = ∏ i : Fin n,if j=i then ∑ x ∈ U,p x*g x else 1 := by
      apply prod_congr rfl;intro i _
      by_cases eq : j=i <;> simp [f,eq,norm]
    _ = _ := by simp

theorem separate_expected (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    (A : Tree Q Z) (n : ℕ) :
    expected (copies M (Fin n)) (blocks U n) (separate n (fun _ => A)) = n*expected M U A := by
  unfold expected
  simp_rw [separate_depth,Nat.cast_sum,mul_sum]
  rw [sum_comm]
  change (∑ j : Fin n,∑ x ∈ blocks U n,(∏ i,M.mass (x i))*(A.depth M.test (x j):ℝ)) = _
  simp_rw [iid_marginal U M.mass (fun x => (A.depth M.test x:ℝ)) norm]
  simp [mul_sum]

def feasibleExpected (M : Model X Q Z) (U : Finset X) (ε : ℝ) (n : ℕ) : Set ℝ :=
  {c | ∃ A : Lottery (Fin n × Q) (Fin n → Z),
    1-ε ≤ A.mean (successMass (copies M (Fin n)) (blocks U n)) ∧
    A.mean (expected (copies M (Fin n)) (blocks U n)) = c}

theorem lottery_upper (M : Model X Q Z) (U : Finset X) (norm : ∑ x ∈ U,M.mass x = 1)
    {ε : ℝ} (ep : 0 ≤ ε) (el : ε ≤ 1) (A : Tree Q Z) (good : exactOn M U A) (z : Z) (n : ℕ) :
    (1-ε)*(n*expected M U A) ∈ feasibleExpected M U ε n := by
  let C := separate n (fun _ => A)
  let G : Tree (Fin n × Q) (Fin n → Z) := .leaf (fun _ => z)
  let L : Lottery (Fin n × Q) (Fin n → Z) := {
    Coin := Bool,coins := univ,prob := fun b => if b then 1-ε else ε,
    nonneg := fun b => by cases b <;> simp <;> linarith,
    normalized := by simp [Fintype.sum_bool],
    policy := fun b => if b then C else G }
  have eq : score (copies M (Fin n)) 1 (blocks U n) C = 1 := by
    change score _ _ (Fintype.piFinset _) (separate _ _) = _
    rw [separate_score]
    simp [success_exact M U norm A good]
  have ok : successMass (copies M (Fin n)) (blocks U n) C = 1 := by
    simpa [score,successMass,accepted] using eq
  have gn : 0 ≤ successMass (copies M (Fin n)) (blocks U n) G := by
    apply sum_nonneg;intro x _;unfold accepted;split <;> simp [Model.nonneg]
  refine ⟨L,?_,?_⟩
  · simp [Lottery.mean,L,Fintype.sum_bool,ok];nlinarith
  · have cost := separate_expected M U norm A n
    change expected _ _ C = _ at cost
    have zero : expected (copies M (Fin n)) (blocks U n) G = 0 := by simp [expected,G,Tree.depth]
    simp [Lottery.mean,L,Fintype.sum_bool,cost,zero]

#print axioms separate_expected
#print axioms lottery_upper
end QueryDiscount
