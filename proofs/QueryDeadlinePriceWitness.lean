import QueryDeadlinePhysical
namespace QueryDiscount.Deadline.PriceWitness
open Finset
open scoped BigOperators

abbrev Raw := Fin 8
abbrev Probe := Fin 4

def mask : Probe → Nat := ![10,29,59,94]
def label : Raw → Nat := ![1,1,1,2,0,0,2,1]
def answer (q : Probe) (x : Raw) : Bool := (mask q).testBit x.val

inductive Tree where
  | leaf (z : Nat)
  | ask (q : Probe) (no yes : Tree)
deriving Repr, DecidableEq

def run : Tree → Raw → Nat × Nat
  | .leaf z,_ => (z,0)
  | .ask q no yes,x =>
    if answer q x then ((run yes x).1,(run yes x).2+1)
    else ((run no x).1,(run no x).2+1)

def left (xs : List Raw) (q : Probe) := xs.filter (fun x => !answer q x)
def right (xs : List Raw) (q : Probe) := xs.filter (answer q)
def homogeneous (xs : List Raw) : Bool := xs.all fun x => xs.all fun y => label x == label y
def hit (w : Raw→Nat) (xs : List Raw) := if homogeneous xs then (xs.map w).sum else 0
def four (f : Probe→Nat) := max (max (f 0) (f 1)) (max (f 2) (f 3))
theorem in_four (f : Probe→Nat) (a : Probe) : f a≤four f := by
  fin_cases a <;> simp [four]

def optimum (w : Raw→Nat) : Nat → List Raw → Nat
  | 0,xs => hit w xs
  | k+1,xs => max (hit w xs)
      (four (fun q => optimum w k (left xs q)+optimum w k (right xs q)))

def cover (w : Raw→Nat) : Nat → Tree → List Raw → Nat
  | 0,_,xs => hit w xs
  | _+1,.leaf _,xs => hit w xs
  | k+1,.ask q l r,xs => cover w k l (left xs q)+cover w k r (right xs q)

/-- Covers use the full compatible cell even when some raws have zero weight. -/
theorem deadline_bound (w : Raw→Nat) (k) (tr : Tree) (xs : List Raw) :
    cover w k tr xs ≤ optimum w k xs := by
  induction k generalizing tr xs with
  | zero => rfl
  | succ k ih =>
    cases tr with
    | leaf z => exact le_max_left _ _
    | ask q l r =>
      exact (add_le_add (ih l _) (ih r _)).trans ((in_four (fun j => optimum w k (left xs j)+optimum w k (right xs j)) q).trans (le_max_right _ _))

def allRows : List Raw := [0,1,2,3,4,5,6,7]
def mass : Raw → Nat := ![1,0,1,1,0,0,0,0]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 600000 in
theorem deadline_counts : (List.range 5).map (fun k => optimum mass k allRows)=[0,0,1,2,3] := by decide

set_option maxRecDepth 30000 in
theorem fastest :
    allRows.map (fun x => optimum (fun y => if y=x then 1 else 0) 2 allRows)=[1,1,1,1,0,0,0,1] := by decide

def lottery : Fin 8 → Tree := ![
  (.ask 1 (.ask 2 (.ask 3 (.leaf 1) (.leaf 2)) (.ask 0 (.leaf 0) (.leaf 1))) (.ask 2 (.leaf 1) (.ask 3 (.leaf 1) (.ask 0 (.leaf 0) (.leaf 2))))),
  (.ask 2 (.ask 1 (.ask 3 (.leaf 1) (.leaf 2)) (.leaf 1)) (.ask 0 (.ask 3 (.ask 1 (.leaf 0) (.leaf 1)) (.leaf 0)) (.ask 1 (.leaf 1) (.leaf 2)))),
  (.ask 1 (.ask 2 (.ask 3 (.leaf 1) (.leaf 2)) (.ask 0 (.leaf 0) (.leaf 1))) (.ask 0 (.ask 2 (.leaf 1) (.ask 3 (.leaf 1) (.leaf 0))) (.leaf 2))),
  (.ask 3 (.ask 1 (.ask 2 (.leaf 1) (.leaf 0)) (.leaf 1)) (.ask 0 (.ask 2 (.ask 1 (.leaf 2) (.leaf 1)) (.leaf 0)) (.ask 1 (.leaf 1) (.leaf 2)))),
  (.ask 3 (.ask 1 (.ask 2 (.leaf 1) (.leaf 0)) (.leaf 1)) (.ask 2 (.ask 1 (.leaf 2) (.leaf 1)) (.ask 0 (.leaf 0) (.ask 1 (.leaf 1) (.leaf 2))))),
  (.ask 2 (.ask 1 (.ask 3 (.leaf 1) (.leaf 2)) (.leaf 1)) (.ask 3 (.ask 1 (.leaf 0) (.leaf 1)) (.ask 0 (.leaf 0) (.ask 1 (.leaf 1) (.leaf 2))))),
  (.ask 1 (.ask 2 (.ask 3 (.leaf 1) (.leaf 2)) (.ask 0 (.leaf 0) (.leaf 1))) (.ask 0 (.ask 3 (.leaf 1) (.ask 2 (.leaf 1) (.leaf 0))) (.leaf 2))),
  (.ask 0 (.ask 3 (.ask 1 (.ask 2 (.leaf 1) (.leaf 0)) (.leaf 1)) (.ask 2 (.ask 1 (.leaf 2) (.leaf 1)) (.leaf 0))) (.ask 1 (.leaf 1) (.leaf 2)))]

def multiplicity : Fin 8 → Nat := ![1,3,3,3,3,2,1,2]
def count (x : Raw) (k : Nat) := ∑i,if (run (lottery i) x).2=k then multiplicity i else 0

set_option maxRecDepth 30000 in
theorem actual_lottery :
    (∀ i x,(run (lottery i) x).1=label x) ∧ (∑i,multiplicity i)=18 ∧
    (∀x,count x 2+count x 3+count x 4=18 ∧ count x 4≤6 ∧ 6*count x 4≤30+count x 2) ∧
    (∀x : Raw,x=4 ∨ x=5 ∨ x=6 → (run (lottery 4) x).2≤3) := by decide

theorem moment (x : Raw) {z : ℝ} (hz : 6≤z) :
    (count x 2:ℝ)*z^2+(count x 3:ℝ)*z^3+(count x 4:ℝ)*z^4 ≤
      6*(z^2+z^3+z^4) := by
  obtain ⟨h,a,b⟩ := actual_lottery.2.2.1 x
  have hh : (count x 2:ℝ)+count x 3+count x 4=18 := by exact_mod_cast h
  have ha : (count x 4:ℝ)≤6 := by exact_mod_cast a
  have hb : 6*(count x 4:ℝ)≤30+count x 2 := by exact_mod_cast b
  have neg : z*((count x 4:ℝ)-6)+(6-count x 2)≤0 := by
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hz) (sub_nonpos.mpr ha)]
  have fac : z^2*(z-1)*(z*((count x 4:ℝ)-6)+(6-count x 2))≤0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (sq_nonneg _) (by linarith)) neg
  linear_combination fac + z^3*hh

#print axioms deadline_bound
#print axioms deadline_counts
#print axioms actual_lottery
#print axioms moment
end QueryDiscount.Deadline.PriceWitness
