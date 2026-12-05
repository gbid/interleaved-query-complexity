import QueryDepthMoments
namespace QueryDiscount.PacketSix
open Finset
open scoped BigOperators
abbrev X := Fin 6
abbrev Q := Fin 64
def w (x : X) : ℕ := (![1,1,1,1,2,5] : Fin 6→ℕ) x
def test (q : Q) (x : X) := q.val.testBit x.val
def cell (s : Q) : Finset X := univ.filter (fun x => test s x)
def part (s q : Q) (y : Bool) : Q := Fin.ofNat 64 (s.val &&& (if y then q.val else 63-q.val))
def table : Array (ℕ×ℕ×ℕ×ℕ) := #[(0, 0, 0, 0), (1, 0, 0, 0), (1, 0, 0, 0), (2, 2, 2, 2), (1, 0, 0, 0), (2, 2, 2, 2), (2, 2, 2, 2), (3, 5, 9, 9), (1, 0, 0, 0), (2, 2, 2, 2), (2, 2, 2, 2), (3, 5, 9, 9), (2, 2, 2, 2), (3, 5, 9, 9), (3, 5, 9, 9), (4, 8, 16, 16), (2, 0, 0, 0), (3, 3, 3, 3), (3, 3, 3, 3), (4, 6, 10, 10), (3, 3, 3, 3), (4, 6, 10, 10), (4, 6, 10, 10), (5, 10, 20, 24), (3, 3, 3, 3), (4, 6, 10, 10), (4, 6, 10, 10), (5, 10, 20, 24), (4, 6, 10, 10), (5, 10, 20, 24), (5, 10, 20, 24), (6, 14, 34, 38), (5, 0, 0, 0), (6, 6, 6, 6), (6, 6, 6, 6), (7, 9, 13, 13), (6, 6, 6, 6), (7, 9, 13, 13), (7, 9, 13, 13), (8, 13, 27, 27), (6, 6, 6, 6), (7, 9, 13, 13), (7, 9, 13, 13), (8, 13, 27, 27), (7, 9, 13, 13), (8, 13, 27, 27), (8, 13, 27, 27), (9, 17, 41, 41), (7, 7, 7, 7), (8, 11, 17, 17), (8, 11, 17, 17), (9, 15, 31, 31), (8, 11, 17, 17), (9, 15, 31, 31), (9, 15, 31, 31), (10, 20, 50, 54), (8, 11, 17, 17), (9, 15, 31, 31), (9, 15, 31, 31), (10, 20, 50, 54), (9, 15, 31, 31), (10, 20, 50, 54), (10, 20, 50, 54), (11, 25, 73, 77)]
def mass (s : Q) := table[s.val]!.1
def m (s : Q) := table[s.val]!.2.1
def lo (s : Q) := table[s.val]!.2.2.1
def hi (s : Q) := table[s.val]!.2.2.2
def live (s : Q) : Bool := (2541748222 : ℕ).testBit s.val
set_option maxHeartbeats 6000000
set_option maxRecDepth 30000

private theorem complement : ∀q : Q,∀x : X,(63-q.val).testBit x.val= !(test q x) := by decide +kernel

theorem child (s q : Q) (y : Bool) : cell (part s q y)=(cell s).filter (fun x => test q x=y) := by
  ext x
  have bound : s.val &&& (if y then q.val else 63-q.val)<64 :=
    lt_of_le_of_lt Nat.and_le_left s.isLt
  simp only [cell,mem_filter,mem_univ,true_and]
  change ((s.val &&& (if y then q.val else 63-q.val))%64).testBit x.val=true ↔ _
  rw [Nat.mod_eq_of_lt bound,Nat.testBit_and]
  cases y <;> simp [complement,test]

theorem weight : ∀s,mass s=∑x∈cell s,w x := by decide +kernel
theorem leaf : ∀s z,(∀x∈cell s,x=z) → m s=0 ∧ lo s=0 ∧ hi s=0 := by decide +kernel
theorem local_cost : ∀s q,m s≤mass s+m (part s q true)+m (part s q false) := by decide +kernel
theorem square : ∀s q,m s=mass s+m (part s q true)+m (part s q false) →
    let a:=part s q true
    let b:=part s q false
    lo s≤mass s+2*(m a+m b)+lo a+lo b ∧ mass s+2*(m a+m b)+hi a+hi b≤hi s := by decide +kernel

def summary : DepthMoments.Table X Q X Q where
  wt := w
  test := test
  target := id
  cell := cell
  child := part
  m := m
  lo := lo
  hi := hi
  partition := child
  leaf := leaf
  mean s q := by rw [←weight];exact local_cost _ _
  square s q := by rw [←weight];exact square _ _

theorem physical (T : Tree Q X) (s : Q) (exactT : ∀x∈cell s,T.output test x=x) :
    m s≤DepthMoments.cost summary s T ∧ (DepthMoments.cost summary s T=m s →
      lo s≤DepthMoments.sqcost summary s T ∧ DepthMoments.sqcost summary s T≤hi s) :=
  DepthMoments.physical summary T s exactT

theorem mandatory : ∀q,m 63=mass 63+m (part 63 q true)+m (part 63 q false) → q=31 ∨ q=32 := by decide +kernel
theorem successors : ∀s q y,live s=true → 0<m s → m s=mass s+m (part s q true)+m (part s q false) →
    live (part s q y)=true := by decide +kernel
theorem proper : live 31=true ∧ ∀s,live s=true → s≠31 → lo s=hi s := by decide +kernel
def least : Tree Q X := (.ask 31 (.ask 3 (.ask 1 (.leaf 0) (.leaf 1)) (.ask 12 (.ask 4 (.leaf 2) (.leaf 3)) (.leaf 4))) (.leaf 5))
def greatest : Tree Q X := (.ask 31 (.ask 15 (.ask 3 (.ask 1 (.leaf 0) (.leaf 1)) (.ask 4 (.leaf 2) (.leaf 3))) (.leaf 4)) (.leaf 5))
def childLeast : Tree Q X := (.ask 3 (.ask 1 (.leaf 0) (.leaf 1)) (.ask 12 (.ask 4 (.leaf 2) (.leaf 3)) (.leaf 4)))
def childGreatest : Tree Q X := (.ask 15 (.ask 3 (.ask 1 (.leaf 0) (.leaf 1)) (.ask 4 (.leaf 2) (.leaf 3))) (.leaf 4))
def realizes (s : Q) (T : Tree Q X) (second : ℕ) :=
  (∀x∈cell s,T.output test x=x) ∧ DepthMoments.cost summary s T=m s ∧ DepthMoments.sqcost summary s T=second
instance (s : Q) (T : Tree Q X) (second : ℕ) : Decidable (realizes s T second) := by unfold realizes;infer_instance
theorem witnesses : realizes 63 least (lo 63) ∧ realizes 63 greatest (hi 63) ∧
    realizes 31 childLeast (lo 31) ∧ realizes 31 childGreatest (hi 31) := by decide +kernel
theorem root_data : mass 63=11 ∧ m 63=25 ∧ mass 63*lo 63-(m 63)^2=178 ∧ mass 63*hi 63-(m 63)^2=222 ∧
    mass 31=6 ∧ m 31=14 ∧ mass 31*lo 31-(m 31)^2=8 ∧ mass 31*hi 31-(m 31)^2=32 := by decide +kernel
#print axioms physical
#print axioms mandatory
#print axioms successors
#print axioms proper
#print axioms witnesses
#print axioms root_data
end QueryDiscount.PacketSix
