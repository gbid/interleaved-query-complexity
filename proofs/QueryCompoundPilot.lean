import QueryCompoundFaces
namespace QueryDiscount.Faces
open Finset
open scoped BigOperators

def readList {n} (s : Bool) : List (Fin n) → Data n → (Data n→Solver n) → Solver n
  | [], a, k => k a
  | i::L, a, k => .ask (i,s) (readList s L (Function.update a i true) k)
                               (readList s L (Function.update a i false) k)

def record {n} (L : List (Fin n)) (v a : Data n) : Data n := fun i => if i∈L then v i else a i

theorem read_replay {n W} (probe : Queries n→W→Bool) (x : W) (s) (L : List (Fin n))
    (a : Data n) (k : Data n→Solver n) :
    let T := readList s L a k
    let N := k (record L (fun i => probe (i,s) x) a)
    T.output probe x=N.output probe x ∧ T.depth probe x=L.length+N.depth probe x := by
  induction L generalizing a with
  | nil =>
    have e : record [] (fun i => probe (i,s) x) a=a := by funext i;simp [record]
    simp [readList,e]
  | cons i L ih =>
    have eq (b : Bool) (hb : probe (i,s) x=b) :
        record L (fun j => probe (j,s) x) (Function.update a i b)=record (i::L) (fun j => probe (j,s) x) a := by
      funext j
      by_cases ji : j=i
      · subst j;by_cases mem : i∈L <;> simp [record,mem,hb]
      · by_cases mem : j∈L <;> simp [record,mem,ji,Function.update_of_ne ji]
    generalize hb : probe (i,s) x = b
    have t := ih (Function.update a i b)
    have e := eq b hb
    cases b <;>
      simp only [readList,Tree.output,Tree.depth,hb,Bool.false_eq_true,ite_false,ite_true,List.length_cons] <;>
      rw [t.1,t.2,e] <;> simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc]

def chooseSide {n} (P : List (Fin n)) (a b : Data n) (coin : Bool) : Bool :=
  if P.any a then true else if P.any b then false else coin

def pilot {n} (P C : List (Fin n)) (coin : Bool) : Solver n :=
  readList true P (fun _ => false) fun a =>
  readList false P (fun _ => false) fun b =>
  readList (chooseSide P a b coin) C (fun i => a i || b i) .leaf

theorem pilot_cap {n W} (probe : Queries n→W→Bool) (x : W) (P C : List (Fin n)) (coin : Bool) :
    (pilot P C coin).depth probe x=P.length+P.length+C.length := by
  unfold pilot
  rw [(read_replay ..).2,(read_replay ..).2,(read_replay ..).2]
  simp [Tree.depth,Nat.add_assoc]

theorem pilot_correct {n} (s coin : Bool) (u : Data n) (P C : List (Fin n))
    (cover : ∀i,i∈P ∨ i∈C) (h : (∃i∈P,u i=true) ∨ s=coin) :
    (pilot P C coin).output (test s) u=u := by
  unfold pilot
  rw [(read_replay ..).1,(read_replay ..).1,(read_replay ..).1]
  simp only [Tree.output]
  let a := record P (fun i => test s (i,true) u) (fun _ => false)
  let b := record P (fun i => test s (i,false) u) (fun _ => false)
  have pick : chooseSide P a b coin=s := by
    rcases h with ⟨i,hi,hu⟩|rfl
    · cases s with
      | false =>
        have ax : P.any a=false := by simp [a,record,test]
        have bx : P.any b=true := List.any_eq_true.mpr ⟨i,hi,by simp [b,record,hi,test,hu]⟩
        simp [chooseSide,ax,bx]
      | true =>
        have ax : P.any a=true := List.any_eq_true.mpr ⟨i,hi,by simp [a,record,hi,test,hu]⟩
        simp [chooseSide,ax]
    · cases s <;> simp [chooseSide,a,b,record,test]
  change record C (fun i => test s (i,chooseSide P a b coin) u) (fun i => a i || b i)=u
  rw [pick]
  funext i
  by_cases hc : i∈C
  · simp [record,hc,test]
  · have hp := (cover i).resolve_right hc
    cases s <;> simp [record,hc,a,b,hp,test]

noncomputable def fairRisk {n} (s : Bool) (A : Lottery (Queries n) (Data n)) :=
  A.mean (fun T => ((losses s T).card : ℝ)) / 2^n

theorem fair_lottery {n m : ℕ} (hm : m<n) (A : Lottery (Queries n) (Data n))
    (cap : ∀i∈A.coins,∀s u,(A.policy i).depth (test s) u≤n+m) :
    1/(4*(2:ℝ)^m)≤max (fairRisk false A) (fairRisk true A) := by
  let L (s : Bool) (T : Solver n) : ℝ := (losses s T).card
  let d := n-m-1
  have count : (2:ℝ)^d ≤ A.mean (L false)+A.mean (L true) := by
    have H := A.mono (fun _ => (2:ℝ)^d) (fun T => L false T+L true T) (by
      intro i hi
      obtain ⟨s,h⟩ := hard_face hm (A.policy i) (cap i hi)
      have v : (2:ℝ)^d≤L s (A.policy i) := by dsimp [d,L];exact_mod_cast h
      cases s <;> dsimp [L] at v ⊢ <;> linarith [Nat.cast_nonneg (α:=ℝ) (losses false (A.policy i)).card,Nat.cast_nonneg (α:=ℝ) (losses true (A.policy i)).card])
    rw [A.mean_const] at H
    simpa [Lottery.mean,mul_add,sum_add_distrib] using H
  have eq : (2:ℝ)^n=2^d*2^m*2 := by
    calc
      _ = (2:ℝ)^(d+m+1) := by congr 1;dsimp [d];omega
      _ = _ := by rw [pow_succ,pow_add]
  have target : (1/(4*(2:ℝ)^m))*2^n=2^d/2 := by
    rw [eq];field_simp;ring
  have pos : 0<(2:ℝ)^n := by positivity
  change _ ≤ max (A.mean (L false)/2^n) (A.mean (L true)/2^n)
  by_contra! h
  have f := (div_lt_iff₀ pos).mp ((le_max_left _ _).trans_lt h)
  have t := (div_lt_iff₀ pos).mp ((le_max_right _ _).trans_lt h)
  rw [target] at f t
  linarith

theorem fair_scans_upper {n} (s : Bool) (P C : List (Fin n)) (cover : ∀i,i∈P ∨ i∈C) :
    (losses s (pilot P C false)).card + (losses s (pilot P C true)).card ≤ 2^(n-P.toFinset.card) := by
  classical
  have good : losses s (pilot P C s)=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u; simp [losses,pilot_correct s s u P C cover (Or.inr rfl)]
  have other (c : Bool) : losses s (pilot P C c)⊆zeros P.toFinset := by
    intro u hu
    have fail : (pilot P C c).output (test s) u≠u := (mem_filter.mp hu).2
    apply Fintype.mem_piFinset.mpr;intro i
    by_cases hi : i∈P
    · have h : u i=false := Bool.eq_false_iff.mpr (fun z => fail (pilot_correct s c u P C cover (Or.inl ⟨i,hi,z⟩)))
      simp [hi,h]
    · simp [hi]
  have h (c : Bool) := (card_le_card (other c)).trans_eq (zeros_card _)
  cases s <;> simp_all

#print axioms fair_scans_upper
#print axioms fair_lottery
#print axioms pilot_cap
#print axioms pilot_correct
end QueryDiscount.Faces
