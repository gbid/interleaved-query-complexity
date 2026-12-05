import QueryPairWords
namespace QueryDiscount.BooleanLift
open Finset PairCertificate
open scoped BigOperators
abbrev Q := Fin 4 ⊕ Fin 3
abbrev Raw (n : ℕ) := Fin n→Fin 4
abbrev Bits (n : ℕ) := Fin n→Fin 4×Bool
abbrev Program (n : ℕ) := Tree (Fin n×Q) (Fin n→Bool)
def probe {n} (q : Fin n×Q) (v : Bits n) : Bool := match q.2 with
  | .inl a => eqProbe a (v q.1).1
  | .inr j => (v q.1).2 && decide (result (v q.1).1=j)
def plant {n} (x : Raw n) : Bits n := fun i => (x i,false)
def flip {n} (x : Raw n) (i : Fin n) (a : Fin 4) : Bits n := Function.update (plant x) i (a,true)
def loss {n} (T : Program n) (v : Bits n) : ℝ := if T.output probe v=fun i => (v i).2 then 0 else 1

def readRest (s : Finset (Fin 4)) : Tree (Fin 4) (Fin 3) :=
  if 0∈s ∨ 1∈s then
    let final : Tree (Fin 4) (Fin 3) := if 3∈s then .ask 3 (.leaf 2) (.leaf 0) else .leaf 0
    if 2∈s then .ask 2 (.leaf 1) final else final
  else if 2∈s then if 3∈s then .ask 2 (.leaf 1) (.leaf 2) else .leaf 1 else .leaf 2

theorem recover : ∀s : Finset (Fin 4),∀x∈s,
    (readRest s).output eqProbe x=result x ∧ ((readRest s).depth eqProbe x)+1≤(s.image result).card := by decide
abbrev SBox n := Fin n→Finset (Fin 4)
abbrev Keys n := Fin n→Finset (Fin 3)
def keep {n} (s : SBox n) (i : Fin n) (a : Fin 4) (y : Bool) : SBox n :=
  Function.update s i ((s i).filter (fun x => eqProbe a x=y))
def mark {n} (j : Keys n) (i : Fin n) (k : Fin 3) : Keys n := Function.update j i (insert k (j i))
def num {n} (j : Keys n) := ∑i,(j i).card
theorem mark_num {n} (j : Keys n) (i : Fin n) (k : Fin 3) : num (mark j i k)≤num j+1 := by
  classical
  have H (v) : (mark j i k v).card=Function.update (fun a => (j a).card) i (insert k (j i)).card v := by
    by_cases h : v=i <;> simp [mark,h,Function.update_of_ne]
  unfold num
  simp_rw [H]
  rw [sum_update_of_mem (mem_univ i),sdiff_singleton_eq_erase,←sum_erase_add univ _ (mem_univ i)]
  have c := card_insert_le k (j i);omega

def finish {n} (s : SBox n) := separate n (fun i => readRest (s i))
theorem finish_ok {n} (s : SBox n) (j : Keys n) (x : Raw n) (mem : ∀i,x i∈s i)
    (haveAll : ∀i,(s i).image result⊆j i) :
    (finish s).depth letterTest x+n≤num j := by
  let M : Model (Fin 4) (Fin 4) (Fin 3) := ⟨fun _ => 0,fun _ => le_rfl,eqProbe,fun _ _ => true⟩
  have h := separate_depth M n (fun i => readRest (s i)) x
  change (finish s).depth letterTest x=_ at h
  rw [h];unfold num
  have bound := sum_le_sum (s:=univ) (fun i _ => ((recover _ _ (mem i)).2).trans (card_le_card (haveAll i)))
  simpa [sum_add_distrib] using bound
theorem finish_ans {n} (s : SBox n) (x : Raw n) (mem : ∀i,x i∈s i) :
    (finish s).output letterTest x=fun i => result (x i) := by
  let M : Model (Fin 4) (Fin 4) (Fin 3) := ⟨fun _ => 0,fun _ => le_rfl,eqProbe,fun _ _ => true⟩
  exact (separate_output M n _ x).trans (funext fun i => (recover _ _ (mem i)).1)

def simulate {n} (s : SBox n) (j : Keys n) : Program n→Tree (Fin n×Fin 4) (Fin n→Fin 3)
  | .leaf _ => finish s
  | .ask (i,.inl a) yes no => .ask (i,a) (simulate (keep s i a true) j yes) (simulate (keep s i a false) j no)
  | .ask (i,.inr k) _ no => simulate s (mark j i k) no

theorem keep_mem {n} (s : SBox n) (x : Raw n) (mem : ∀i,x i∈s i) (i : Fin n) (a : Fin 4) :
    ∀k,x k∈keep s i a (eqProbe a (x i)) k := by
  intro k;by_cases h : k=i <;> simp [keep,h,Function.update_of_ne,mem]

theorem keep_imp {n} (s : SBox n) (x : Raw n) (i h : Fin n) (a v : Fin 4)
    (ok : v∈keep s i a (eqProbe a (x i)) h) :
    v∈s h ∧ probe (i,.inl a) (flip x h v)=eqProbe a (x i) := by
  by_cases e : i=h
  · subst h;simpa [keep,probe,flip] using ok
  · simpa [keep,Function.update_of_ne (Ne.symm e),probe,flip,Function.update_of_ne e,plant] using ok

theorem mark_imp {n} (j : Keys n) (x : Raw n) (i h : Fin n) (k : Fin 3) (v : Fin 4)
    (miss : result v∉mark j i k h) :
    result v∉j h ∧ probe (i,.inr k) (flip x h v)=false := by
  by_cases e : i=h
  · subst h;simpa [mark,probe,flip,and_comm] using miss
  · simpa [mark,Function.update_of_ne (Ne.symm e),probe,flip,Function.update_of_ne e,plant] using miss
#print axioms recover
#print axioms finish_ok
end QueryDiscount.BooleanLift
