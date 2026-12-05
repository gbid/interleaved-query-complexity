import QueryBatchPrice

namespace QueryDiscount.BatchPolicy
open Finset Cert GridRecursion BatchPrice
open scoped BigOperators
variable {X Q Z I : Type} [Fintype I] [DecidableEq I]

def Reach (M : Model X Q Z) (q : Q) : List I → Box X I → Box X I → Prop
  | [], S, T => T=S
  | i::l, S, T => ∃y,Reach M q l (next M S (i,q) y) T

/-- All tests in this round are fixed when the list is chosen. Only the
continuation can read the entire list of answers. -/
def commit (M : Model X Q Z) (q : Q) : List I → Box X I →
    (Box X I → Program I Q Z) → Program I Q Z
  | [], S, K => K S
  | i::l,S,K => .ask (i,q) (commit M q l (next M S (i,q) true) K)
      (commit M q l (next M S (i,q) false) K)

inductive Batched (M : Model X Q Z) : ℕ → ℕ → Program I Q Z → Prop
  | stop (d b : ℕ) (z : I→Z) : Batched M d b (.leaf z)
  | ask {d b : ℕ} (q : Q) (l : List I) (S : Box X I) (K : Box X I→Program I Q Z)
      (distinct : l.Nodup) (room : l.length ≤ b)
      (future : ∀T, Reach M q l S T → Batched M d (b-l.length) (K T)) :
      Batched M (d+1) b (commit M q l S K)

theorem coords (M : Model X Q Z) (q : Q) (l : List I) (nd : l.Nodup) (S T : Box X I)
    (reached : Reach M q l S T) (k : I) :
    (k∈l → ∃y,T k=child M (S k) q y) ∧ (k∉l → T k=S k) := by
  induction l generalizing S with
  | nil => change T=S at reached;subst T;simp
  | cons i l ih =>
    obtain ⟨y,hit⟩ := reached
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp nd
    obtain ⟨inside,outside⟩ := ih distinct _ hit
    by_cases eq : k=i
    · subst k
      have untouched := outside absent
      simp only [next,Function.update_self] at untouched
      exact ⟨fun _ => ⟨y,untouched⟩,fun h => False.elim (h List.mem_cons_self)⟩
    · have old : next M S (i,q) y k=S k := by simp [next,Function.update_of_ne eq]
      simpa [List.mem_cons,eq,old] using And.intro inside outside

theorem reach_inventory [DecidableEq X] (M : Model X Q Z) (S T : Box X I) (i : I)
    (a : Action M (S i)) {l : List I} (nd : l.Nodup) (all : ∀k,k∈l ↔ S k=S i)
    (hit : Reach M a.val l S T) : inventory T < inventory S := by
  classical
  have split : (child M (S i) a.val true).card+(child M (S i) a.val false).card=(S i).card := by
    simpa only [child,Bool.eq_false_iff] using card_filter_add_card_filter_not (s:=S i) (fun x => M.test a.val x=true)
  have yt := a.property true
  have nt := a.property false
  apply decrease S T (S i) (child M (S i) a.val true) (child M (S i) a.val false)
    (mem_image_of_mem S (mem_univ i)) (by omega) (by omega) split
  intro k
  obtain ⟨inside,outside⟩ := coords M a.val l nd S T hit k
  by_cases hk : k∈l
  · obtain ⟨y,eq⟩ := inside hk
    rw [(all k).mp hk] at eq
    cases y <;> simp [eq]
  · exact Or.inr (Or.inr ⟨outside hk,fun eq => hk ((all k).mpr eq)⟩)

variable [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z]

theorem cost (M : Model X Q Z) (q : Q) (l : List I) (S : Box X I)
    (K : Box X I→Program I Q Z) (x : I→X) :
    ∃T,Reach M q l S T ∧ (commit M q l S K).depth (copies M I).test x=
      (K T).depth (copies M I).test x+l.length := by
  induction l generalizing S with
  | nil => exact ⟨S,rfl,rfl⟩
  | cons i l ih =>
    let y := M.test q (x i)
    obtain ⟨T,hit,eq⟩ := ih (next M S (i,q) y)
    refine ⟨T,⟨y,hit⟩,?_⟩
    cases ans : M.test q (x i) <;> simp [y,ans,copies] at eq <;> simp [commit,Tree.depth,copies,ans,eq,Nat.add_assoc]

theorem cap (M : Model X Q Z) {d b : ℕ} {P : Program I Q Z} (h : Batched M d b P)
    (x : I→X) : P.depth (copies M I).test x≤b := by
  induction h with
  | stop => exact Nat.zero_le _
  | ask q l S K nd room valid ih =>
    obtain ⟨T,hit,eq⟩ := cost M q l S K x
    rw [eq];have upper := ih T hit;omega

theorem loss_bound (M : Model X Q Z) (q : Q) (l : List I) (S : Box X I)
    (K : Box X I→Program I Q Z) (f : Box X I→ℝ)
    (upper : ∀T,Reach M q l S T → loss M T (K T)≤f T) :
    loss M S (commit M q l S K) ≤ evaluate M q l f S := by
  induction l generalizing S with
  | nil => exact upper S rfl
  | cons i l ih =>
    rw [commit,loss_ask,evaluate]
    exact add_le_add (ih _ (fun T hit => upper T ⟨true,hit⟩)) (ih _ (fun T hit => upper T ⟨false,hit⟩))

#print axioms reach_inventory
#print axioms cap
#print axioms loss_bound
end QueryDiscount.BatchPolicy
