import QueryPairBounds
namespace QueryDiscount.PairCertificate
open Finset
open scoped BigOperators

def exceptionalBit (x : Fin 4) := decide (2≤x.val)
def result (x : Fin 4) : Fin 3 := ![0,0,1,2] x
def rawWeight (x y : Fin 4) : ℕ :=
  if exceptionalBit x then (if exceptionalBit y then 319 else 1381)
  else if exceptionalBit y then 1381 else 6919
def rawMass (u v : Fin 16) := ∑ x : Fin 4,∑y : Fin 4,
  if u.val.testBit x.val && v.val.testBit y.val then rawWeight x y else 0

set_option maxRecDepth 16000
set_option maxHeartbeats 0

theorem raw_partitions :
    (∀u v,rawMass u v=mass (rawbox u v) ∧ rawbox u v=rawbox v u) ∧
    (∀u : Fin 16,settled (cnt u)=true ↔
      ∀x y : Fin 4,u.val.testBit x.val=true → u.val.testBit y.val=true → result x=result y) ∧
    (∀x y,319≤rawWeight x y) ∧ rawMass 15 15=40000 := by decide

/-- Revealing one of two indistinguishable ordinary labels on a certified
row leaves the partner's conditional probability ratio unchanged. -/
theorem incidental : ∀u v : Fin 16,∀q : Fin 4,settled (cnt u)=true →
    ∀w : Fin 16, (w=single q ∨ w=without u q) →
      u.val.testBit q.val=true → ∀r : Fin 4,
      rawMass w (single r)*rawMass u v=rawMass u (single r)*rawMass w v := by decide

def eqProbe (q x : Fin 4) := decide (q=x)
def ordinaryTree (swap : Bool) : Tree (Fin 4) (Fin 3) :=
  .ask (if swap then 1 else 0) (.leaf 0)
    (.ask (if swap then 0 else 1) (.leaf 0) (.ask 2 (.leaf 1) (.leaf 2)))
def exceptionalTree (swap : Bool) : Tree (Fin 4) (Fin 3) :=
  .ask (if swap then 3 else 2) (.leaf (if swap then 2 else 1))
    (.ask (if swap then 2 else 3) (.leaf (if swap then 1 else 2)) (.leaf 0))
theorem scanners : (∀s x,(ordinaryTree s).output eqProbe x=result x ∧
       (exceptionalTree s).output eqProbe x=result x) ∧
    (∀x,let a := (ordinaryTree false).depth eqProbe x
        let b := (ordinaryTree true).depth eqProbe x
        let c := (exceptionalTree false).depth eqProbe x
        let d := (exceptionalTree true).depth eqProbe x
        if exceptionalBit x then a=3 ∧ b=3 ∧ min c d=1 ∧ max c d=2
        else min a b=1 ∧ max a b=2 ∧ c=2 ∧ d=2) := by decide
#print axioms raw_partitions
#print axioms incidental
#print axioms scanners
end QueryDiscount.PairCertificate
