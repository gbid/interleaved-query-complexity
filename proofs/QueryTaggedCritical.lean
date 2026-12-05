import QueryDepthMoments
namespace QueryDiscount.TaggedCritical
open Finset
open scoped BigOperators
abbrev X := Fin 5
abbrev Q := Fin 32
def base (x : X) : ℕ := (![5,2,1,1,1] : Fin 5→ℕ) x
def test (q : Q) (x : X) := q.val.testBit x.val
def cell (s : Q) : Finset X := univ.filter (fun x => test s x)
def part (s q : Q) (y : Bool) : Q := Fin.ofNat 32 (s.val &&& (if y then q.val else 31-q.val))
def mass (s : Q) := ∑x∈cell s,base x
def table : Array (ℕ×ℕ×ℕ) := #[(0,0,0), (0,0,0), (0,0,0), (7,7,7), (0,0,0), (6,6,6), (3,3,3), (11,17,17), (0,0,0), (6,6,6), (3,3,3), (11,17,17), (2,2,2), (9,13,13), (6,10,10), (15,31,31), (0,0,0), (6,6,6), (3,3,3), (11,17,17), (2,2,2), (9,13,13), (6,10,10), (15,31,31), (2,2,2), (9,13,13), (6,10,10), (15,31,31), (5,9,9), (13,27,27), (10,20,24), (20,50,54)]
def m (s : Q) := table[s.val]!.1
def lo (s : Q) := table[s.val]!.2.1
def hi (s : Q) := table[s.val]!.2.2
set_option maxHeartbeats 2500000
set_option maxRecDepth 15000

theorem child : ∀s q y,cell (part s q y)=(cell s).filter (fun x => test q x=y) := by decide +kernel
theorem leaf : ∀s z,(∀x∈cell s,x=z) → m s=0 ∧ lo s=0 ∧ hi s=0 := by decide +kernel
theorem local_cost : ∀s q,m s≤mass s+m (part s q true)+m (part s q false) := by decide +kernel
theorem local_square : ∀s q,m s=mass s+m (part s q true)+m (part s q false) →
    let A := part s q true
    let B := part s q false
    lo s ≤ mass s+2*(m A+m B)+lo A+lo B ∧
    mass s+2*(m A+m B)+hi A+hi B ≤ hi s := by decide +kernel
theorem mandatory : ∀q,m 31=mass 31+m (part 31 q true)+m (part 31 q false) → q=1 ∨ q=30 := by decide +kernel
theorem root_data : m 31=20 ∧ lo 31=50 ∧ hi 31=54 ∧ m 30=10 ∧ lo 30=20 ∧ hi 30=24 := by decide +kernel

def summary : DepthMoments.Table X Q X Q where
  wt := base
  test := test
  target := id
  cell := cell
  child := part
  m := m
  lo := lo
  hi := hi
  partition := child
  leaf := leaf
  mean := local_cost
  square := local_square

def cost := DepthMoments.cost summary
def square := DepthMoments.sqcost summary

theorem physical (T : Tree Q X) (s : Q) (ex : ∀x∈cell s,T.output test x=x) :
    m s≤cost s T ∧ (cost s T=m s → lo s ≤ square s T ∧ square s T≤hi s) :=
  DepthMoments.physical summary T s ex

def balanced : Tree Q X := .ask 1 (.leaf 0) (.ask 6 (.ask 2 (.leaf 1) (.leaf 2)) (.ask 8 (.leaf 3) (.leaf 4)))
def chain : Tree Q X := .ask 1 (.leaf 0) (.ask 2 (.leaf 1) (.ask 4 (.leaf 2) (.ask 8 (.leaf 3) (.leaf 4))))

theorem witnesses : (∀x,balanced.output test x=x ∧ chain.output test x=x) ∧
    cost 31 balanced=20 ∧ square 31 balanced=50 ∧ cost 31 chain=20 ∧ square 31 chain=54 := by decide +kernel

#print axioms physical
#print axioms mandatory
#print axioms root_data
#print axioms witnesses
end QueryDiscount.TaggedCritical
