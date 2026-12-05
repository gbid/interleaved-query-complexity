import QueryCosts
namespace QueryDiscount.Tagged
open Finset
open scoped BigOperators
abbrev Input := Bool × Fin 6
abbrev Q := Fin 4

def flag (x : Input) := x.1
def test (q : Q) (x : Input) : Bool :=
  if q=0 then x.1 else if q=1 then decide (x.2=2 ∨ x.2=3 ∨ x.2=5)
  else if q=2 then decide (x.2=1 ∨ x.2=3 ∨ x.2=4) else decide (4≤x.2.val)
abbrev Out := Fin 3
def answer (x : Input) : Out := if flag x then (if xor (test 1 x) (test 2 x) then 2 else 1) else 0
def cat (x : Input) : Fin 3 := if !flag x then 0 else if test 3 x then 1 else 2
def cost (risk : Bool) (x : Input) : ℕ :=
  if cat x=0 then 0 else if risk then (if cat x=1 then 1 else 3) else 2

def certified (S : Finset Q) (x : Input) :=
  ∀y : Input,(∀q∈S,test q x=test q y) → answer x=answer y
instance (S : Finset Q) (x : Input) : Decidable (certified S x) := inferInstanceAs (Decidable (∀y : Input,_ → _))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem finite_certificate : ∀ (S : Finset Q) (x : Input), certified S x →
    1≤S.card ∧ (flag x=true → ∃ q∈S,q≠0) ∧
    ∀ q∈S,q≠0 → 1+cost (decide (q=3)) x≤S.card := by decide

def trace {Z : Type} : Tree Q Z → Input → List Q
  | .leaf _,_ => []
  | .ask q l r,x => q::(if test q x then trace l x else trace r x)

def headHard {Z : Type} : Tree Q Z → Option Q
  | .leaf _ => none
  | .ask q l _ => if q=0 then headHard l else some q

theorem trace_agrees {Z : Type} (T : Tree Q Z) (x y : Input) (same : ∀q∈trace T x,test q x=test q y) :
    T.output test x=T.output test y := by
  induction T with
  | leaf => rfl
  | ask q l r hl hr =>
    have eq := same q (by simp [trace])
    cases z : test q x
    · simp [Tree.output,z,←eq,hr (fun i hi => same i (by simp [trace,z,hi]))]
    · simp [Tree.output,z,←eq,hl (fun i hi => same i (by simp [trace,z,hi]))]

theorem trace_length {Z : Type} (T : Tree Q Z) (x : Input) : (trace T x).length=T.depth test x := by
  induction T with
  | leaf => rfl
  | ask q l r hl hr => cases h : test q x <;> simp [trace,Tree.depth,h,hl,hr]

theorem head_trace {Z : Type} (T : Tree Q Z) (x : Input) (hx : flag x=true) :
    match headHard T with
    | none => ∀q∈trace T x,q=0
    | some j => j≠0 ∧ j∈trace T x := by
  induction T with
  | leaf => simp [trace,headHard]
  | ask q l r hl hr =>
    by_cases zero : q=0
    · subst q
      simp only [headHard,ite_true,trace,test,flag] at hx ⊢
      simp only [hx,ite_true]
      cases e : headHard l <;> simp only [e] at hl ⊢
      · intro q h;rcases List.mem_cons.mp h with eq|tail;exact eq;exact hl q tail
      · exact ⟨hl.1,List.mem_cons_of_mem _ hl.2⟩
    · simp [headHard,zero,trace]

theorem classify (T : Tree Q Out) (exactT : ∀x,T.output test x=answer x) :
    ∀x : Input,1+cost (decide (headHard T=some 3)) x≤T.depth test x := by
  classical
  intro x
  let S := (trace T x).toFinset
  have cert : certified S x := fun y hy => (exactT x).symm.trans ((trace_agrees T x y (fun q h => hy q (List.mem_toFinset.mpr h))).trans (exactT y))
  have C := finite_certificate S x cert
  have depth : S.card ≤ T.depth test x := (List.toFinset_card_le (trace T x)).trans_eq (trace_length T x)
  by_cases hx : flag x=true
  · have hh := head_trace T x hx
    cases e : headHard T with
    | none =>
      rw [e] at hh
      obtain ⟨q,hq,nz⟩ := C.2.1 hx
      exact False.elim (nz (hh q (List.mem_toFinset.mp hq)))
    | some j =>
      rw [e] at hh
      simpa using (C.2.2 j (List.mem_toFinset.mpr hh.2) hh.1).trans depth
  · simpa [cost,cat,hx] using C.1.trans depth

def safe : Tree Q Out :=
  .ask 0 (.ask 1 (.ask 2 (.leaf 1) (.leaf 2)) (.ask 2 (.leaf 2) (.leaf 1))) (.leaf 0)
def risky : Tree Q Out :=
  .ask 0 (.ask 3 (.leaf 2) (.ask 1 (.ask 2 (.leaf 1) (.leaf 2)) (.ask 2 (.leaf 2) (.leaf 1)))) (.leaf 0)

theorem attainable : ∀x : Input,safe.output test x=answer x ∧ risky.output test x=answer x ∧
    safe.depth test x=1+cost false x ∧ risky.depth test x=1+cost true x := by decide

#print axioms classify
#print axioms attainable
end QueryDiscount.Tagged
