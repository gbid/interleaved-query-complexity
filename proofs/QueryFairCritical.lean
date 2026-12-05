import QueryFairCertificate
import QueryDepthMoments
namespace QueryDiscount.FairCritical
open Finset
open scoped BigOperators
abbrev X := Fair.X
abbrev Q := Fair.Q
abbrev S := Option Fair.S
def target (x : X) := Fair.test 4 x && (if xor (Fair.test 0 x) (Fair.test 1 x) then Fair.test 3 x else Fair.test 2 x)
def cell : S→Finset X | none => ∅ | some s => Fair.set s
def child : S→Q→Bool→S
  | none,_,_ => none
  | some s,q,y => if Fair.digit s q=2 then some (Fair.step s q y) else if decide (Fair.digit s q=1)=y then some s else none
def table : Array (ℕ×ℕ×ℕ) := #[(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (2,2,2), (0,0,0), (0,0,0), (2,2,2), (2,2,2), (2,2,2), (8,16,16), (2,2,2), (0,0,0), (6,10,10), (0,0,0), (2,2,2), (6,10,10), (6,10,10), (6,10,10), (16,40,40), (0,0,0), (0,0,0), (2,2,2), (0,0,0), (0,0,0), (2,2,2), (2,2,2), (2,2,2), (8,16,16), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (2,2,2), (0,0,0), (6,10,10), (0,0,0), (2,2,2), (6,10,10), (6,10,10), (6,10,10), (16,40,40), (0,0,0), (2,2,2), (6,10,10), (2,2,2), (0,0,0), (6,10,10), (6,10,10), (6,10,10), (16,40,40), (0,0,0), (2,2,2), (6,10,10), (2,2,2), (0,0,0), (6,10,10), (6,10,10), (6,10,10), (16,40,40), (4,4,4), (4,4,4), (16,32,32), (4,4,4), (4,4,4), (16,32,32), (16,32,32), (16,32,32), (48,144,160), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (2,2,2), (0,0,0), (6,10,10), (0,0,0), (2,2,2), (6,10,10), (6,10,10), (6,10,10), (16,40,40), (6,10,10), (0,0,0), (14,30,30), (0,0,0), (6,10,10), (14,30,30), (14,30,30), (14,30,30), (32,88,88), (0,0,0), (2,2,2), (6,10,10), (2,2,2), (0,0,0), (6,10,10), (6,10,10), (6,10,10), (16,40,40), (2,2,2), (2,2,2), (4,4,4), (2,2,2), (2,2,2), (4,4,4), (4,4,4), (4,4,4), (8,8,8), (6,10,10), (4,4,4), (14,30,30), (4,4,4), (6,10,10), (14,30,30), (14,30,30), (14,30,30), (32,88,88), (0,0,0), (6,10,10), (14,30,30), (6,10,10), (0,0,0), (14,30,30), (14,30,30), (14,30,30), (32,88,88), (4,4,4), (6,10,10), (14,30,30), (6,10,10), (4,4,4), (14,30,30), (14,30,30), (14,30,30), (32,88,88), (12,20,20), (12,20,20), (32,80,80), (12,20,20), (12,20,20), (32,80,80), (32,80,80), (32,80,80), (80,272,288)]
def data : S→ℕ×ℕ×ℕ | none => (0,0,0) | some s => table[s.val]!
def actual (s : S) := (cell s).card
def size : S→ℕ | none => 0 | some s => 2^(List.count 2 (List.ofFn (Fair.digit s)))
def m (s : S) := (data s).1
def lo (s : S) := (data s).2.1
def hi (s : S) := (data s).2.2
set_option maxHeartbeats 3500000
set_option maxRecDepth 20000

theorem partition (s : S) (q : Q) (y : Bool) : cell (child s q y)=(cell s).filter (fun x => Fair.test q x=y) := by
  cases s with
  | none => simp [cell,child]
  | some s =>
    by_cases free : Fair.digit s q=2
    · simpa [cell,child,free] using Fair.child_set s q y free
    · have eq := Fair.fixed s q free
      by_cases good : decide (Fair.digit s q=1)=y
      · simp only [child,if_neg free,if_pos good,cell]
        exact (filter_true_of_mem (fun x hx => (eq x hx).trans good)).symm
      · simp only [child,if_neg free,if_neg good,cell]
        exact (filter_false_of_mem (fun x hx h => good ((eq x hx).symm.trans h))).symm

theorem size_check : ∀s : S,actual s=size s := by decide +kernel
theorem leaf_check : ∀s z,(∀x∈cell s,target x=z)→m s=0 ∧ lo s=0 ∧ hi s=0 := by decide +kernel
theorem mean_check : ∀s q,m s≤size s+m (child s q true)+m (child s q false) := by decide +kernel
theorem sq_check : ∀s q,m s=size s+m (child s q true)+m (child s q false) →
    let a:=child s q true
    let b:=child s q false
    lo s ≤ size s+2*(m a+m b)+lo a+lo b ∧ size s+2*(m a+m b)+hi a+hi b ≤ hi s := by decide +kernel

def summary : DepthMoments.Table X Q Bool S where
  wt := fun _ => 1
  test := Fair.test
  target := target
  cell := cell
  child := child
  m := m
  lo := lo
  hi := hi
  partition := partition
  leaf := leaf_check
  mean s q := by simpa [←size_check,actual] using mean_check s q
  square s q := by simpa [←size_check,actual] using sq_check s q

def root : S := some 242
theorem first_probe : ∀q : Q,size root+m (child root q true)+m (child root q false)=
    (if q=4 then 80 else 96) := by decide +kernel
theorem root_data : m root=80 ∧ lo root=272 ∧ hi root=288 ∧
    m (child root 4 true)=48 ∧ lo (child root 4 true)=144 ∧ hi (child root 4 true)=160 ∧
    m (child root 4 false)=0 := by decide +kernel

theorem physical (T : Tree Q Bool) (ex : ∀x,T.output Fair.test x=target x) :
    80≤(∑x,T.depth Fair.test x) ∧ ((∑x,T.depth Fair.test x)=80 →
      272≤(∑x,(T.depth Fair.test x)^2) ∧ (∑x,(T.depth Fair.test x)^2)≤288) := by
  have H := DepthMoments.physical summary T root (fun x _ => ex x)
  simpa [DepthMoments.cost,DepthMoments.sqcost,summary,root_data.1,root_data.2.1,root_data.2.2.1,
    show cell root=univ from Fair.total] using H

def readBit (q : Q) : Tree Q Bool := .ask q (.leaf true) (.leaf false)
def address (b : Bool) : Tree Q Bool := if b then (.ask 1 (readBit 2) (readBit 3)) else (.ask 1 (readBit 3) (readBit 2))
def parity (inv : Bool) : Tree Q Bool := .ask 0 (.ask 1 (.leaf inv) (.leaf (!inv))) (.ask 1 (.leaf (!inv)) (.leaf inv))
def safe : Tree Q Bool := .ask 4 (.ask 0 (address true) (address false)) (.leaf false)
def risky : Tree Q Bool := .ask 4 (.ask 2 (.ask 3 (.leaf true) (parity true)) (.ask 3 (parity false) (.leaf false))) (.leaf false)
theorem witnesses : (∀x,safe.output Fair.test x=target x ∧ risky.output Fair.test x=target x) ∧
    (∑x,safe.depth Fair.test x)=80 ∧ (∑x,(safe.depth Fair.test x)^2)=272 ∧
    (∑x,risky.depth Fair.test x)=80 ∧ (∑x,(risky.depth Fair.test x)^2)=288 := by decide +kernel
#print axioms physical
#print axioms first_probe
#print axioms root_data
#print axioms witnesses
end QueryDiscount.FairCritical
