import QueryReliabilityNeighbors
namespace QueryDiscount.Plant
open Finset
open scoped BigOperators
variable {J P Z : Type} [Fintype J] [DecidableEq J]
abbrev Cube (J : Type) := J→Bool
def swapSide (j : J) (c : Bool) : Equiv.Perm (Cube J) where
  toFun x := Function.update x j (xor c (x j))
  invFun x := Function.update x j (xor c (x j))
  left_inv x := by ext k;by_cases e : k=j <;> simp [e]
  right_inv x := by ext k;by_cases e : k=j <;> simp [e]

def switched (S : Finset J) (j : J) (c : Bool) := swapSide j (if j∈S then false else c)
def positive (j : J) (side : Bool) (x : Cube J) := decide (x j=side)
structure Encoder (J : Type) (S : Finset J) where
  perm : Equiv.Perm (Cube J)
  fixed : ∀u j,j∈S→perm u j=u j

def fork (j : J) (side : Bool) {S : Finset J} (a b : Encoder J (insert j S)) :
    Encoder J (insert j S) := by
  let f (u : Cube J) := if positive j side u then a.perm u else b.perm u
  let g (u : Cube J) := if positive j side u then a.perm.symm u else b.perm.symm u
  have keep (d : Encoder J (insert j S)) (u : Cube J) :
      positive j side (d.perm u)=positive j side u := by simp [positive,d.fixed u j (mem_insert_self _ _)]
  have inv (d : Encoder J (insert j S)) (u : Cube J) :
      positive j side (d.perm.symm u)=positive j side u := by
    simpa using (keep d (d.perm.symm u)).symm
  refine ⟨⟨f,g,?_,?_⟩,?_⟩
  · intro u;cases h : positive j side u <;> simp [f,g,h,keep]
  · intro u;cases h : positive j side u <;> simp [f,g,h,inv]
  · intro u k hk;cases h : positive j side u <;> simp [f,h,a.fixed u k hk,b.fixed u k hk]

def encode (group : P→J) (side : P→Bool) : (Tree P Z)→(S : Finset J)→Encoder J S
  | .leaf _,_ => ⟨Equiv.refl _,fun _ _ _ => rfl⟩
  | .ask q a b,S =>
    let j := group q
    let d := fork j (side q) (encode group side a (insert j S)) (encode group side b (insert j S))
    ⟨(switched S j (side q)).trans d.perm,by
      intro u k hk
      rw [Equiv.trans_apply,d.fixed _ k (mem_insert_of_mem hk)]
      by_cases eq : k=j
      · subst k;simp [switched,swapSide,hk]
      · simp [switched,swapSide,eq]⟩

def hits (group : P→J) (side : P→Bool) : (Tree P Z)→Cube J→Finset J
  | .leaf _,_ => ∅
  | .ask q a b,x => if positive (group q) (side q) x then insert (group q) (hits group side a x) else hits group side b x

def remaining (S H : Finset J) (u : Cube J) := ∑k,if k∈H then 0 else if k∈S then 1 else 1+(u k).toNat

theorem step (S H : Finset J) (j : J) (c : Bool) (u : Cube J) :
    let v := switched S j c u
    let K := if positive j c v then insert j H else H
    remaining S H u ≤ remaining (insert j S) K v+1 := by
  intro v K
  let d (k : J) := if k∈H then 0 else if k∈S then 1 else 1+(u k).toNat
  let e (k : J) := if k∈K then 0 else if k∈insert j S then 1 else 1+(v k).toNat
  have same (k) (kj : k≠j) : d k=e k := by
    have ve : v k=u k := by simp [v,switched,swapSide,kj]
    cases z : positive j c v <;> simp [d,e,K,z,kj,ve]
  have atj : d j≤e j+1 := by
    by_cases h : j∈H <;> by_cases s : j∈S <;> cases c <;> cases b : u j <;> simp [d,e,v,K,switched,swapSide,positive,h,s,b]
  change ∑k,d k≤(∑k,e k)+1
  rw [←sum_erase_add _ d (mem_univ j),←sum_erase_add _ e (mem_univ j)]
  have s : (∑k∈univ.erase j,d k)=∑k∈univ.erase j,e k := sum_congr rfl (fun k hk => same k (mem_erase.mp hk).1)
  rw [s];omega

theorem cover_depth (group : P→J) (side : P→Bool) (T : Tree P Z) (S H : Finset J) (u : Cube J) :
    let x := (encode group side T S).perm u
    (∀j,j∈H ∨ j∈hits group side T x) →
    remaining S H u≤T.depth (fun q v => positive (group q) (side q) v) x := by
  induction T generalizing S H u with
  | leaf z =>
    intro x h
    have mem (j:J) : j∈H := (h j).resolve_right (by simp [hits])
    simp [remaining,mem,Tree.depth]
  | ask q a b ia ib =>
    intro x h
    let j := group q
    let c := side q
    let v := switched S j c u
    let A := encode group side a (insert j S)
    let B := encode group side b (insert j S)
    have unfoldx : x=if positive j c v then A.perm v else B.perm v := rfl
    have bound := step S H j c u
    cases z : positive j c v with
    | false =>
      have eq : x=B.perm v := by simpa [z] using unfoldx
      have br : positive (group q) (side q) x=false := by rw [eq];change positive j c (B.perm v)=_;simpa [positive,B.fixed v j (mem_insert_self _ _)] using z
      have hv (k) : k∈H ∨ k∈hits group side b (B.perm v) := by simpa only [hits,br,Bool.false_eq_true,ite_false,←eq] using h k
      have ih := ib (insert j S) H v hv
      simp only [show positive j c (switched S j c u)=false from z,Bool.false_eq_true,ite_false] at bound
      simp only [Tree.depth,br,Bool.false_eq_true,ite_false];rw [eq];exact bound.trans (Nat.add_le_add_right ih 1)
    | true =>
      have eq : x=A.perm v := by simpa [z] using unfoldx
      have br : positive (group q) (side q) x=true := by rw [eq];change positive j c (A.perm v)=_;simpa [positive,A.fixed v j (mem_insert_self _ _)] using z
      have hv (k) : k∈insert j H ∨ k∈hits group side a (A.perm v) := by
        have h0 := h k
        simp only [hits,br,ite_true,mem_insert] at h0
        rw [←eq];simp only [mem_insert];tauto
      have ih := ia (insert j S) (insert j H) v hv
      simp only [show positive j c (switched S j c u)=true from z,ite_true] at bound
      simp only [Tree.depth,br,ite_true];rw [eq];exact bound.trans (Nat.add_le_add_right ih 1)
#print axioms cover_depth
end QueryDiscount.Plant
