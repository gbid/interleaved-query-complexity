import QueryCosts
namespace QueryDiscount.BitTrace
variable {X Z : Type}
abbrev Bit := Fin 4

def trace (test : Bit→X→Bool) : Tree Bit Z→X→List Bit
  | .leaf _,_ => []
  | .ask q l r,x => q::(if test q x then trace test l x else trace test r x)

def headHard : Tree Bit Z→Option Bit
  | .leaf _ => none
  | .ask q l _ => if q=0 then headHard l else some q

theorem agrees (t : Bit→X→Bool) (T : Tree Bit Z) (x y : X)
    (same : ∀q∈trace t T x,t q x=t q y) : T.output t x=T.output t y := by
  induction T with
  | leaf => rfl
  | ask q l r hl hr =>
    have eq := same q (by simp [trace])
    cases z : t q x
    · simp [Tree.output,z,←eq,hr (fun i hi => same i (by simp [trace,z,hi]))]
    · simp [Tree.output,z,←eq,hl (fun i hi => same i (by simp [trace,z,hi]))]

theorem length (t : Bit→X→Bool) (T : Tree Bit Z) (x : X) : (trace t T x).length=T.depth t x := by
  induction T with
  | leaf => rfl
  | ask q l r hl hr => cases h : t q x <;> simp [trace,Tree.depth,h,hl,hr]

theorem head_trace (t : Bit→X→Bool) (T : Tree Bit Z) (x : X) (hx : t 0 x=true) :
    match headHard T with
    | none => ∀q∈trace t T x,q=0
    | some j => j≠0 ∧ j∈trace t T x := by
  induction T with
  | leaf => simp [trace,headHard]
  | ask q l r hl hr =>
    by_cases zero : q=0
    · subst q
      simp only [headHard,ite_true,trace,hx]
      cases e : headHard l <;> simp only [e] at hl ⊢
      · intro q h;rcases List.mem_cons.mp h with eq|tail;exact eq;exact hl q tail
      · exact ⟨hl.1,List.mem_cons_of_mem _ hl.2⟩
    · simp [headHard,zero,trace]
end QueryDiscount.BitTrace
