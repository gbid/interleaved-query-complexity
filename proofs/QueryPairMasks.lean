import QueryPairReplay
import QueryPairMoment
namespace QueryDiscount.PairCertificate
open Finset
open scoped BigOperators
abbrev Masks := Fin 16 × Fin 16
abbrev Atom := Fin 4 × Fin 4
abbrev Ask := Bool × Fin 4
abbrev Out := Fin 3 × Fin 3
def cell (S : Masks) : Finset Atom := univ.filter fun x =>
  S.1.val.testBit x.1.val && S.2.val.testBit x.2.val
def test (j : Ask) (x : Atom) := if j.1 then decide (j.2=x.2) else decide (j.2=x.1)
def answer (x : Atom) : Out := (result x.1,result x.2)
def split (S : Masks) (j : Ask) (y : Bool) : Masks :=
  if j.1 then (S.1,splitMask S.2 j.2 y) else (splitMask S.1 j.2 y,S.2)
def weight (S : Masks) := rawMass S.1 S.2
def fits (i : ℕ) (S : Masks) := compatible i S.1 S.2
abbrev index := Fin 53
set_option maxHeartbeats 500000
set_option maxRecDepth 5000

theorem finite_cells :
    (∀S : Masks,weight S=∑x∈cell S,rawWeight x.1 x.2) ∧
    (∀S : Masks,∀j : Ask,∀y : Bool,cell (split S j y)=(cell S).filter (fun x => test j x=y)) ∧
    (∀S : Masks,0<weight S ↔ 0<S.1.val ∧ 0<S.2.val) ∧
    (∀S : Masks,∀j : Ask,weight (split S j true)+weight (split S j false)=weight S) ∧
    (∀S : Masks,0<weight S → (∃z:Out,∀x∈cell S,answer x=z) →
      settled (cnt S.1)=true ∧ settled (cnt S.2)=true) := by
  have rawbit : ∀(u : Fin 16) (q x : Fin 4) (y : Bool),
      (splitMask u q y).val.testBit x.val =
        (u.val.testBit x.val && decide (decide (q=x)=y)) := by decide
  have nonempty : ∀u : Fin 16,0<u.val → ∃x : Fin 4,u.val.testBit x.val=true := by decide
  have positive : ∀(u v : Fin 16),0<rawMass u v ↔ 0<u.val ∧ 0<v.val := by decide
  have symmetry (u v : Fin 16) : rawMass u v=rawMass v u := by
    rw [(raw_partitions.1 u v).1,(raw_partitions.1 v u).1,(raw_partitions.1 u v).2]
  refine ⟨?_,?_,fun S => positive S.1 S.2,?_,?_⟩
  · intro ⟨u,v⟩;simp only [weight,rawMass,cell,sum_filter,Fintype.sum_prod_type]
  · intro ⟨u,v⟩ ⟨r,q⟩ y
    ext ⟨x₁,x₂⟩
    cases r <;> simp [split,cell,test,rawbit,and_assoc,and_comm,and_left_comm]
  · intro ⟨u,v⟩ ⟨r,q⟩
    cases r with
    | false => exact raw_mass_split u v q
    | true =>
      change rawMass u (splitMask v q true)+rawMass u (splitMask v q false)=rawMass u v
      rw [symmetry u (splitMask v q true),symmetry u (splitMask v q false),symmetry u v]
      exact raw_mass_split v u q
  · intro ⟨u,v⟩ h ⟨z,hz⟩
    obtain ⟨pu,pv⟩ := (positive u v).mp h
    obtain ⟨x,hx⟩ := nonempty u pu
    obtain ⟨y,hy⟩ := nonempty v pv
    constructor
    · apply (raw_partitions.2.1 u).2
      intro i j hi hj
      have A:= hz (i,y) (by simp [cell,hi,hy])
      have B:= hz (j,y) (by simp [cell,hj,hy])
      exact congrArg Prod.fst (A.trans B.symm)
    · apply (raw_partitions.2.1 v).2
      intro i j hi hj
      have A:= hz (x,i) (by simp [cell,hi,hx])
      have B:= hz (x,j) (by simp [cell,hj,hx])
      exact congrArg Prod.snd (A.trans B.symm)

noncomputable def model : Model Atom Ask Out := ⟨fun x => rawWeight x.1 x.2/40000,
  fun x => by positivity,test,fun x z => decide (answer x=z)⟩
theorem physical_mass (S : Masks) : Cert.localMass model (cell S)=(weight S:ℝ)/40000 := by
  unfold Cert.localMass
  change (∑x∈cell S,(rawWeight x.1 x.2:ℝ)/40000)=_
  rw [←sum_div,finite_cells.1 S,Nat.cast_sum]
theorem physical_known (S : Masks) (sp : 0<weight S) (h : Cert.known model (cell S)) :
    settled (cnt S.1)=true ∧ settled (cnt S.2)=true := by
  apply finite_cells.2.2.2.2 S sp
  obtain ⟨z,hz⟩ := h
  exact ⟨z,fun x hx => of_decide_eq_true (hz x hx)⟩

#print axioms finite_cells
end QueryDiscount.PairCertificate
