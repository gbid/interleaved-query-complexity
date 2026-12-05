import QueryBooleanLiftCells
namespace QueryDiscount.BooleanLift
open Finset PairCertificate
open scoped BigOperators
noncomputable section

def baseTest (q : Q) (v : Fin 4×Bool) : Bool := match q with
  | .inl a => eqProbe a v.1
  | .inr j => v.2 && decide (result v.1=j)
def model : Model (Fin 4×Bool) Q Bool := ⟨fun _ => 0,fun _ => le_rfl,baseTest,fun v z => decide (v.2=z)⟩
def finalKey (j : Fin 3) : Tree Q Bool := .ask (.inr j) (.leaf true) (.leaf false)
def extend {n} (T : Tree (Fin n×Fin 4) (Fin n→Fin 3)) : Program n :=
  T.substitute (fun iq => (iq.1,.inl iq.2)) (fun labels => separate n (fun i => finalKey (labels i)))
def hidden {n} (v : Bits n) : Raw n := fun i => (v i).1
theorem extend_depth {n} (T : Tree (Fin n×Fin 4) (Fin n→Fin 3)) (v : Bits n) :
    (extend T).depth probe v=T.depth letterTest (hidden v)+n := by
  let k := fun labels : Fin n→Fin 3 => separate n (fun i => finalKey (labels i))
  have p := substitute_depth T (fun iq => (iq.1,Sum.inl iq.2)) k letterTest probe (hidden v) v (fun _ => rfl)
  let labels := T.output letterTest (hidden v)
  have last := separate_depth model n (fun i => finalKey (labels i)) v
  change (k labels).depth probe v=_ at last
  have count : (k labels).depth probe v=n := by
    rw [last];simp [model,finalKey,Tree.depth,baseTest]
  exact p.trans (congrArg (fun u => T.depth letterTest (hidden v)+u) count)
theorem extend_loss {n} (T : Tree (Fin n×Fin 4) (Fin n→Fin 3)) (v : Bits n) :
    loss (extend T) v≤wordLoss T (hidden v) := by
  by_cases good : T.output letterTest (hidden v)=fun i => result ((v i).1)
  · let k := fun labels : Fin n→Fin 3 => separate n (fun i => finalKey (labels i))
    have p := substitute_output T (fun iq => (iq.1,Sum.inl iq.2)) k letterTest probe (hidden v) v (fun _ => rfl)
    rw [good] at p
    have last := separate_output model n (fun i => finalKey (result (v i).1)) v
    have eq : (extend T).output probe v=fun i => (v i).2 := by
      apply p.trans
      apply last.trans;funext i;simp [model,finalKey,Tree.output,baseTest]
    rw [loss,if_pos eq];unfold wordLoss;split <;> norm_num
  · have g : T.output letterTest (hidden v)≠fun i => result (hidden v i) := good
    rw [wordLoss,if_neg g];unfold loss;split <;> norm_num
#print axioms extend_depth
#print axioms extend_loss
end
end QueryDiscount.BooleanLift
