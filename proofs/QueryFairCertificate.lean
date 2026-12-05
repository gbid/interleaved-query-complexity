import QueryFairTable
namespace QueryDiscount.Fair
open Finset
open scoped BigOperators
abbrev X := Fin 32
abbrev Q := Fin 5
abbrev S := Fin 243
def test (q : Q) (x : X) := x.val.testBit q.val
def ans (x : X) := test 4 x && (987:ℕ).testBit (x.val%16)
def digit (s : S) (q : Q) := s.val/3^q.val%3
def step (s : S) (q : Q) (b : Bool) : S := ⟨s.val-(2-b.toNat)*3^q.val,lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
def set (s : S) := (univ:Finset X).filter (fun x => ∀q,digit s q=2 ∨ digit s q=(test q x).toNat)
def bound (s : S) (b : Bool) (k : ℕ) := ((if b then data[s.val]!.2 else data[s.val]!.1)/64^k)%64
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000
theorem leaf_spec : ∀s z,(∀x∈set s,ans x=z)→∀k : Fin 6,(set s).card≤bound s false k := by decide +kernel
theorem jet : ∀s q, digit s q=2 →∀ a b : Bool,∃r : Bool,∀k : Fin 5,
    bound (step s q true) a k+bound (step s q false) b k≤bound s r (k.val+1) := by decide +kernel
theorem child_set : ∀s q b,digit s q=2→set (step s q b)=(set s).filter (fun x => test q x=b) := by decide +kernel
theorem fixed : ∀s q,digit s q≠2→∀x∈set s,test q x=decide (digit s q=1) := by decide +kernel
theorem total : set 242=univ := by decide +kernel
theorem roots : ∀k : Fin 6,bound 242 false k=(![0,16,16,16,32,32] : Fin 6→ℕ) k
    ∧ bound 242 true k=(![0,16,16,24,28,32] : Fin 6→ℕ) k := by decide +kernel

end QueryDiscount.Fair
