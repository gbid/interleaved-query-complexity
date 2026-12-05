import QueryPriorNet

namespace QueryDiscount.Faces
open Finset
open scoped BigOperators

abbrev Queries (n : ℕ) := Fin n × Bool
abbrev Data (n : ℕ) := Fin n → Bool
abbrev Solver (n : ℕ) := Tree (Queries n) (Data n)

def test {n} (s : Bool) (q : Queries n) (u : Data n) := (s == q.2) && u q.1

def missTrace {P O : Type} : ℕ → Tree P O → List P
  | 0, _ => []
  | _+1, .leaf _ => []
  | k+1, .ask q _ b => q :: missTrace k b

def rest {P O : Type} : ℕ → Tree P O → Tree P O
  | 0, T => T
  | _+1, .leaf z => .leaf z
  | k+1, .ask _ _ b => rest k b

theorem prefix_length {P O : Type} (k : ℕ) (T : Tree P O) :
    (missTrace k T).length ≤ k ∧ ((missTrace k T).length=k ∨ ∃z,rest k T=.leaf z) := by
  induction k generalizing T with
  | zero => simp [missTrace]
  | succ k ih =>
    cases T with
    | leaf z => simp [missTrace,rest]
    | ask q a b =>
      obtain ⟨le,stop⟩ := ih b
      simp only [missTrace,List.length_cons,rest]
      constructor
      · omega
      · rcases stop with h|h
        · exact Or.inl (by omega)
        · exact Or.inr h

theorem replay {P O W : Type} (probe : P→W→Bool) (x : W) (k) (T : Tree P O)
    (miss : ∀q∈missTrace k T, probe q x=false) :
    T.output probe x=(rest k T).output probe x ∧
      T.depth probe x=(missTrace k T).length+(rest k T).depth probe x := by
  induction k generalizing T with
  | zero => simp [missTrace,rest]
  | succ k ih =>
    cases T with
    | leaf z => simp [missTrace,rest]
    | ask q a b =>
      have m := miss q (by simp [missTrace])
      obtain ⟨out,dep⟩ := ih b (fun j hj => miss j (by simp [missTrace,hj]))
      simp only [Tree.output,Tree.depth,m,Bool.false_eq_true,ite_false,missTrace,List.length_cons,rest,out,dep,true_and,eq_self]
      omega

def live {n} (L : List (Queries n)) (s : Bool) : List (Fin n) :=
  (L.filter (fun q => q.2==s)).map Prod.fst

theorem split_length {n} (L : List (Queries n)) :
    (live L false).length+(live L true).length=L.length := by
  induction L with
  | nil => simp [live]
  | cons q L ih => cases h : q.2 <;> simp [live,List.filter_cons,h] at ih ⊢ <;> omega

noncomputable def zeros {n} (S : Finset (Fin n)) : Finset (Data n) :=
  Fintype.piFinset (fun i => if i∈S then {false} else univ)

theorem zeros_card {n} (S : Finset (Fin n)) : (zeros S).card=2^(n-S.card) := by
  classical
  unfold zeros
  rw [Fintype.card_piFinset]
  calc
    _ = ∏i : Fin n, (if i∈S then 1 else 2) := by apply prod_congr rfl;intro i _;split <;> simp
    _ = 2^(n-S.card) := by
      rw [←prod_sdiff (s₁:=S) (s₂:=univ) (f:=fun i => if i∈S then 1 else 2) (subset_univ _)]
      have left : (∏ i ∈ univ \ S, (if i∈S then 1 else 2))=2^(univ \ S).card := by
        calc
          _ = ∏ _i ∈ univ \ S, 2 := by apply prod_congr rfl;intro i hi;simp [(mem_sdiff.mp hi).2]
          _ = _ := by simp
      have right : (∏ i ∈ S, (if i∈S then 1 else 2))=1 := prod_eq_one (fun i hi => by simp [hi])
      rw [left,right,mul_one,card_sdiff_of_subset (subset_univ _)]
      simp

def outputs {P O : Type} [DecidableEq O] : ℕ → Tree P O → Finset O
  | 0, .leaf z => {z}
  | 0, .ask _ _ _ => ∅
  | _+1, .leaf z => {z}
  | k+1, .ask _ a b => outputs k a ∪ outputs k b

theorem output_bound {P O : Type} [DecidableEq O] (k : ℕ) (T : Tree P O) :
    (outputs k T).card≤2^k := by
  induction k generalizing T with
  | zero => cases T <;> simp [outputs]
  | succ k ih =>
    cases T with
    | leaf z => simpa [outputs] using (Nat.one_le_pow (k+1) 2 (by decide))
    | ask q a b => simpa [outputs,pow_succ,Nat.mul_two] using (card_union_le _ _).trans (Nat.add_le_add (ih a) (ih b))

theorem output_in {P O W : Type} [DecidableEq O] (probe : P→W→Bool) (x : W)
    (k : ℕ) (T : Tree P O) (cap : T.depth probe x≤k) :
    T.output probe x∈outputs k T := by
  induction k generalizing T with
  | zero =>
    cases T with
    | leaf z => simp [Tree.output,outputs]
    | ask q a b => simp [Tree.depth] at cap
  | succ k ih =>
    cases T with
    | leaf z => simp [Tree.output,outputs]
    | ask q a b =>
      cases h : probe q x <;> simp only [Tree.depth,h,Bool.false_eq_true,ite_false,ite_true] at cap <;>
        simp only [Tree.output,h,Bool.false_eq_true,ite_false,ite_true,outputs,mem_union]
      · exact Or.inr (ih b (by omega))
      · exact Or.inl (ih a (by omega))

noncomputable def losses {n} (s : Bool) (T : Solver n) : Finset (Data n) :=
  univ.filter (fun u => T.output (test s) u≠u)

theorem hard_face {n m : ℕ} (hm : m<n) (T : Solver n)
    (cap : ∀s u,T.depth (test s) u≤n+m) :
    ∃s : Bool, 2^(n-m-1)≤(losses s T).card := by
  classical
  let k := 2*m+1
  let L := missTrace k T
  have len := prefix_length k T
  obtain ⟨s,hs⟩ : ∃s : Bool,(live L s).length≤m := by
    by_cases h : (live L false).length≤m
    · exact ⟨false,h⟩
    · refine ⟨true,?_⟩
      have hh := split_length L
      have le : L.length≤2*m+1 := len.1
      omega
  let S := (live L s).toFinset
  have sm : S.card≤m := (List.toFinset_card_le _).trans hs
  have rp (u) (hu : u∈zeros S) := replay (test s) u k T (by
    intro q hq
    by_cases eq : q.2=s
    · have hmem : q.1∈S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simp [eq]⟩,rfl⟩)
      have v := Fintype.mem_piFinset.mp hu q.1
      simp [hmem] at v
      simp [test,eq,v]
    · simp [test,Ne.symm eq])
  let D := n-m-1
  have bad (u) (hu : u∈zeros S) : (rest k T).depth (test s) u≤D := by
    obtain h|⟨z,h⟩ := len.2
    · have src := cap s u
      rw [(rp u hu).2,h] at src
      dsimp [k] at src
      dsimp [D,k]
      omega
    · simp [h,Tree.depth]
  have sub : zeros S⊆outputs D (rest k T) ∪ losses s T := by
    intro u hu
    by_cases correct : T.output (test s) u=u
    · apply mem_union_left
      rw [←correct,(rp u hu).1]
      exact output_in (test s) u D (rest k T) (bad u hu)
    · apply mem_union_right
      simpa [losses] using correct
  have upper := (card_le_card sub).trans (card_union_le _ _)
  have size := output_bound D (rest k T)
  rw [zeros_card] at upper
  have ex : D+1≤n-S.card := by dsimp [D];omega
  have twice : 2^D*2 ≤ 2^(n-S.card) := by
    rw [←pow_succ]
    exact Nat.pow_le_pow_right (by decide) ex
  exact ⟨s,by change 2^D≤_; omega⟩

#print axioms hard_face
end QueryDiscount.Faces
