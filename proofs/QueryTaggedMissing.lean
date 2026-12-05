import QueryDeadlineSaddle
namespace QueryDiscount.Missing
open Finset
open scoped BigOperators
abbrev X := Bool×Bool
abbrev Z := Option Bool
abbrev Pair (n : ℕ) := Fin n×Bool
abbrev Word (n : ℕ) := Fin n→X
abbrev Data (n : ℕ) := Fin n→Bool
abbrev Run (n : ℕ) := Tree (Pair n) (Fin n→Z)
def answer (x : X) : Z := if x.1 then none else some x.2
def localTest (q : Bool) (x : X) := if q then x.1 else x.2
noncomputable def model : Model X Bool Z := ⟨fun _ => 1/4,fun _ => by norm_num,localTest,fun x z => decide (z=answer x)⟩
def probe {n} (q : Pair n) (x : Word n) := localTest q.2 (x q.1)
def plant {n} (u : Data n) (j : Option (Fin n)) (i : Fin n) : X := (decide (j=some i),u i)
def loss {n} (T : Run n) (x : Word n) : ℝ := if T.output probe x=fun i => answer (x i) then 0 else 1
theorem loss_non {n} (T : Run n) (x : Word n) : 0≤loss T x := by unfold loss;split <;> norm_num
theorem clash {n} (T : Run n) {x y : Word n} (same : T.output probe x=T.output probe y)
    (diff : (fun i => answer (x i))≠fun i => answer (y i)) : 1≤loss T x+loss T y := by
  unfold loss;split <;> split <;> simp_all
def path {P O W : Type} (t : P→W→Bool) : Tree P O→W→List P
  | .leaf _,_ => []
  | .ask q a b,x => q::(if t q x then path t a x else path t b x)
theorem path_len {P O W : Type} (t : P→W→Bool) (T : Tree P O) (x) : (path t T x).length=T.depth t x := by
  induction T with
  | leaf => rfl
  | ask q a b ia ib => cases h : t q x <;> simp [path,Tree.depth,h,ia,ib]
theorem replay {P O W : Type} (t : P→W→Bool) (T : Tree P O) (x y)
    (agree : ∀j∈path t T x,t j x=t j y) :
    path t T x=path t T y ∧ T.output t x=T.output t y := by
  induction T with
  | leaf => exact ⟨rfl,rfl⟩
  | ask q a b ia ib =>
    have e := agree q (by simp [path])
    cases h : t q x with
    | false =>
      obtain ⟨l,r⟩ := ib (fun j hj => agree j (by simp [path,h,hj]))
      simp [path,Tree.output,h,←e,l,r]
    | true =>
      obtain ⟨l,r⟩ := ia (fun j hj => agree j (by simp [path,h,hj]))
      simp [path,Tree.output,h,←e,l,r]
noncomputable def chooseMissing {n} (L : List (Pair n)) (h : ∃q,q∉L) := Classical.choose h
theorem missing {n} (T : Run n) (cap : ∀x,T.depth probe x<2*n) (u : Data n) :
    ∃q,q∉path probe T (plant u none) := by
  classical
  by_contra! h
  let L := path probe T (plant u none)
  have size := List.toFinset_card_le L
  have eq : L.toFinset=univ := eq_univ_of_forall (fun i => List.mem_toFinset.mpr (h i))
  rw [eq,card_univ] at size
  have := cap (plant u none);rw [←path_len] at this
  simp [Pair,Fintype.card_prod] at size;unfold L at size;omega
noncomputable def pick {n} (T : Run n) (cap : ∀x,T.depth probe x<2*n) (u) :=
  chooseMissing (path probe T (plant u none)) (missing T cap u)
theorem absent {n} (T : Run n) (cap : ∀x,T.depth probe x<2*n) (u) :
    pick T cap u∉path probe T (plant u none) := Classical.choose_spec (missing T cap u)
def toggle {n} (u : Data n) (i : Fin n) : Data n := Function.update u i (!u i)
noncomputable def flip {n} (T : Run n) (cap : ∀x,T.depth probe x<2*n) (u) :=
  if (pick T cap u).2 then u else toggle u (pick T cap u).1
theorem flip_replay {n} (T : Run n) (cap : ∀x,T.depth probe x<2*n) (u) :
    path probe T (plant u none)=path probe T (plant (flip T cap u) none) ∧
    T.output probe (plant u none)=T.output probe (plant (flip T cap u) none) := by
  apply replay
  intro j hj
  unfold flip;split
  · rfl
  · rename_i flag
    have nf : (pick T cap u).2=false := Bool.eq_false_iff.mpr flag
    by_cases v : j.2=true
    · simp [probe,localTest,plant,v]
    · have h : j.1≠(pick T cap u).1 := by
        intro e;apply absent T cap u;rw [show pick T cap u=j from Prod.ext e.symm (nf.trans (Bool.eq_false_iff.mpr v).symm)];exact hj
      simp [probe,localTest,plant,v,toggle,h]
theorem flip_pick {n} (T : Run n) (cap : ∀x,T.depth probe x<2*n) (u) :
    pick T cap (flip T cap u)=pick T cap u := by
  unfold pick;congr 1;exact (flip_replay T cap u).1.symm
theorem flip_inv {n} (T : Run n) (cap : ∀x,T.depth probe x<2*n) : Function.Involutive (flip T cap) := by
  intro u
  change (if (pick T cap (flip T cap u)).2 then _ else _)=u
  rw [flip_pick];cases f : (pick T cap u).2 <;> simp [flip,f,toggle,Function.update_idem]
theorem cover {n} (T : Run n) (cap : ∀x,T.depth probe x<2*n) (u) :
    1≤loss T (plant u none)+loss T (plant (flip T cap u) none)+∑j,loss T (plant u (some j)) := by
  let q := pick T cap u
  have nn := sum_nonneg (s:=(univ:Finset (Fin n))) (fun j _ => loss_non T (plant u (some j)))
  cases f : q.2 with
  | false =>
    have diff : (fun i => answer (plant u none i))≠fun i => answer (plant (flip T cap u) none i) := by
      intro eq;have atq := congrFun eq q.1
      have g : (pick T cap u).2=false := f
      simp [answer,plant,flip,g,toggle,q] at atq
    linarith [clash T (flip_replay T cap u).2 diff]
  | true =>
    have rp : T.output probe (plant u none)=T.output probe (plant u (some q.1)) := by
      apply (replay _ _ _ _ ?_).2
      intro j hj;by_cases g : j.2=true
      · have d : q.1≠j.1 := by
          intro e;apply absent T cap u;rw [show pick T cap u=j from Prod.ext e (f.trans g.symm)];exact hj
        simp [probe,localTest,plant,g,d]
      · simp [probe,localTest,plant,g]
    have diff : (fun i => answer (plant u none i))≠fun i => answer (plant u (some q.1) i) := by
      intro eq;have h := congrFun eq q.1;simp [answer,plant] at h
    have z := clash T rp diff
    have one := single_le_sum (f:=fun j => loss T (plant u (some j))) (fun j _ => loss_non _ _) (mem_univ q.1)
    linarith [loss_non T (plant (flip T cap u) none)]
theorem hard {n} (T : Run n) (cap : ∀x,T.depth probe x<2*n) :
    (Fintype.card (Data n):ℝ)≤2*∑u,loss T (plant u none)+∑j,∑u,loss T (plant u (some j)) := by
  let e := (flip_inv T cap).toPerm _
  have s := sum_le_sum (s:=(univ:Finset (Data n))) (fun u _ => cover T cap u)
  have perm := Equiv.sum_comp e (fun u => loss T (plant u none))
  change (∑u,loss T (plant (flip T cap u) none))=∑u,loss T (plant u none) at perm
  rw [sum_add_distrib,sum_add_distrib,perm,sum_comm (f:=fun u j => loss T (plant u (some j)))] at s
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one,two_mul] using s
#print axioms hard
end QueryDiscount.Missing
