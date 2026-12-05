import QueryBitTrace
import QueryTaggedLaw
namespace QueryDiscount.BooleanGadget
open Finset
open scoped BigOperators
abbrev Input := Fin 4→Bool
abbrev Q := Fin 4
def test (i : Q) (x : Input) := x i
def odd (x : Input) := xor (x 1) (x 2)
def even (x : Input) := (!odd x).toNat
def answer (x : Input) := x 0 && (x 3 || odd x)
def cat (x : Input) : Fin 3 := if !(x 0) then 0 else if x 3 then 1 else 2
def fee (r : Bool) (x : Input) := Tagged.fees r (cat x)
def certified (S : Finset Q) (x : Input) := ∀ y : Input,(∀q∈S,x q=y q) → answer x=answer y
instance (S : Finset Q) (x : Input) : Decidable (certified S x) := inferInstanceAs (Decidable (∀ y : Input,_ → _))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem finite_certificate : ∀ (S : Finset Q) (x : Input), certified S x →
    1≤S.card ∧ (x 0=true → ∃ q∈S,q≠0) ∧ ∀q∈S,q≠0 →
    1+fee (decide (q=3)) x≤S.card+even x := by decide

def chooseRisk (T : Tree Q Bool) := decide (BitTrace.headHard T=some 3)
theorem classify (T : Tree Q Bool) (exactT : ∀ x,T.output test x=answer x) (x : Input) :
    1+fee (chooseRisk T) x≤T.depth test x+even x := by
  classical
  let S := (BitTrace.trace test T x).toFinset
  have cert : certified S x := fun y hy => (exactT x).symm.trans ((BitTrace.agrees test T x y
    (fun q h => hy q (List.mem_toFinset.mpr h))).trans (exactT y))
  have C := finite_certificate S x cert
  have depth : S.card ≤ T.depth test x := (List.toFinset_card_le _).trans_eq (BitTrace.length test T x)
  by_cases hx : x 0=true
  · have hh := BitTrace.head_trace test T x hx
    unfold chooseRisk
    cases e : BitTrace.headHard T with
    | none =>
      rw [e] at hh
      obtain ⟨q,hq,nz⟩ := C.2.1 hx
      exact False.elim (nz (hh q (List.mem_toFinset.mp hq)))
    | some j =>
      rw [e] at hh
      simpa using (C.2.2 j (List.mem_toFinset.mpr hh.2) hh.1).trans (Nat.add_le_add_right depth _)
  · simp [fee,Tagged.fees,cat,hx];omega
end QueryDiscount.BooleanGadget
