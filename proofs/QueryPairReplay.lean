import QueryPairPhysical
namespace QueryDiscount.PairCertificate

def compress (u : Cell) : Cell := if u.2=0 then (1,0) else u
def compressBox (s : Box) : Box := canon (compress s.1) (compress s.2)
def compatible (i : ℕ) (u v : Fin 16) := compressBox nodes[i]!.box=compressBox (rawbox u v)
instance (i : ℕ) (u v : Fin 16) : Decidable (compatible i u v) :=
  inferInstanceAs (Decidable (compressBox nodes[i]!.box=compressBox (rawbox u v)))
def splitMask (u : Fin 16) (q : Fin 4) (y : Bool) :=
  if u.val.testBit q.val then (if y then single q else without u q) else (if y then 0 else u)

def behavior (i : ℕ) (u v : Fin 16) (q : Fin 4) : Bool := Id.run do
  let s := nodes[i]!.box
  if u=0 ∨ v=0 ∨ !decide (compressBox s=compressBox (rawbox u v)) then return true
  let l := splitMask u q true
  let r := splitMask u q false
  let A := mass (rawbox u v)
  let B := mass (rawbox l v)
  let C := mass (rawbox r v)
  if (B=0 ∨ C=0 ∨ settled (cnt u)) then
    return decide ((0<B → compatible i l v) ∧ (0<C → compatible i r v))
  return nodes[i]!.edges.any fun e => decide (
    compatible e.yes l v ∧ compatible e.no r v ∧
    B*mass s=mass nodes[e.yes]!.box*A ∧ C*mass s=mass nodes[e.no]!.box*A)

set_option maxRecDepth 32000
set_option maxHeartbeats 0

def testNode (i : ℕ) := (List.finRange 16).all fun u => (List.finRange 16).all fun v =>
  if decide (u.val>0 ∧ v.val>0 ∧ compatible i u v) then
    (List.finRange 4).all fun q => behavior i u v q
  else true
theorem raw_steps : (List.range 53).all testNode=true := by decide
theorem final_states : ∀i : Fin 53,∀u v : Fin 16,0<u.val → 0<v.val → compatible i.val u v →
    settled (cnt u)=true → settled (cnt v)=true → nodes[i.val]!.work=0 := by decide

theorem raw_mass_split : ∀u v : Fin 16,∀q : Fin 4,
    rawMass (splitMask u q true) v+rawMass (splitMask u q false) v=rawMass u v := by decide

#print axioms raw_steps
#print axioms final_states
end QueryDiscount.PairCertificate
