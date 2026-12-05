import QueryPairMasks
namespace QueryDiscount.PairCertificate
open Finset
open scoped BigOperators
set_option maxRecDepth 3000
set_option maxHeartbeats 500000
def Active (i : ℕ) (S : Masks) (j : Ask) := ∃e∈nodes[i]!.edges,
  fits e.yes (split S j true) ∧ fits e.no (split S j false) ∧
  weight (split S j true)*mass nodes[i]!.box=mass nodes[e.yes]!.box*weight S ∧
  weight (split S j false)*mass nodes[i]!.box=mass nodes[e.no]!.box*weight S

def fast (S : Masks) := mass (rawbox S.1 S.2)
theorem fast_eq (S : Masks) : fast S=weight S := (raw_partitions.1 S.1 S.2).1.symm
def passCheck (i : ℕ) (S : Masks) (j : Ask) :=
  decide (0<fast (split S j false) → compatible i (split S j false).1 (split S j false).2) &&
  decide (0<fast (split S j true) → compatible i (split S j true).1 (split S j true).2)
def edgeCheck (i : ℕ) (S : Masks) (j : Ask) (e : Edge) := decide (
  compatible e.yes (split S j true).1 (split S j true).2 ∧
  compatible e.no (split S j false).1 (split S j false).2 ∧
  fast (split S j true)*mass nodes[i]!.box=mass nodes[e.yes]!.box*fast S ∧
  fast (split S j false)*mass nodes[i]!.box=mass nodes[e.no]!.box*fast S)
def checkMove (i : ℕ) (S : Masks) (j : Ask) := passCheck i S j || nodes[i]!.edges.any (edgeCheck i S j)
def checkNode (i : ℕ) := (List.finRange 16).all fun u => (List.finRange 16).all fun v =>
  if (u.val>0 ∧ v.val>0 ∧ compatible i u v) then [false,true].all fun b =>
    (List.finRange 4).all fun q => checkMove i (u,v) (b,q)
  else true
set_option maxHeartbeats 0 in
set_option maxRecDepth 32000 in
theorem checked : (List.range 53).all checkNode=true := by decide

#print axioms checked
end QueryDiscount.PairCertificate
