import QueryBooleanLaw
import QueryExponentBounds
namespace QueryDiscount.BooleanGadget
open Finset
open scoped BigOperators
def flag (x : Input) := x 0
noncomputable def model : Model Input Q Bool := ⟨μ,fun x => (mu_pos x).le,test,fun x z => decide (answer x=z)⟩
noncomputable def tagModel : Model Input Q Bool := ⟨μ,fun x => (mu_pos x).le,test,fun x b => decide (flag x=b)⟩
def probe : Tree Q Bool := .ask 0 (.leaf true) (.leaf false)
def rest (r h : Bool) : Tree Q Bool :=
  if !h then .leaf false else
    if r then .ask 3 (.leaf true) (.ask 1 (.ask 2 (.leaf false) (.leaf true)) (.ask 2 (.leaf true) (.leaf false)))
    else .ask 1 (.ask 2 (.ask 3 (.leaf true) (.leaf false)) (.leaf true))
      (.ask 2 (.leaf true) (.ask 3 (.leaf true) (.leaf false)))
def extra (r : Bool) (x : Input) : ℕ := if r then fee true x else if flag x then 2+even x else 0
theorem rest_ok : ∀r x,(rest r (flag x)).output test x=answer x ∧ (rest r (flag x)).depth test x=extra r x := by decide
theorem probe_ok : ∀x,probe.output test x=flag x ∧ probe.depth test x=1 := by decide

def mode {n} (tags : Fin n→Bool) := decide (509*n<768*∑ i,(tags i).toNat)
def scan (n : ℕ) : Tree (Fin n×Q) (Fin n→Bool) :=
  (separate n (fun _ => probe)).substitute id (fun tags => separate n (fun i => rest (mode tags) (tags i)))

theorem scan_ok (n : ℕ) (x : Fin n→Input) :
    (scan n).output (copies model (Fin n)).test x=(fun i => answer (x i)) ∧
    (scan n).depth (copies model (Fin n)).test x=n+∑i,extra (mode (fun j => flag (x j))) (x i) := by
  let T := separate n (fun _ => probe)
  let u := (copies model (Fin n)).test
  let tags := fun i => flag (x i)
  have out : T.output u x=tags := (separate_output tagModel n _ x).trans (funext fun i => (probe_ok _).1)
  have depth : T.depth u x=n := by
    rw [show T.depth u x=_ from separate_depth tagModel n _ x];simp only [show ∀x,probe.depth tagModel.test x=1 from fun x => (probe_ok x).2];simp
  let k := fun tags : Fin n→Bool => separate n (fun i => rest (mode tags) (tags i))
  constructor
  · rw [show (scan n).output u x=_ from substitute_output T id k u u x x (fun _ => rfl),out]
    exact (separate_output model n _ x).trans (funext fun i => (rest_ok (mode tags) (x i)).1)
  · rw [show (scan n).depth u x=_ from substitute_depth T id k u u x x (fun _ => rfl),depth,out]
    congr 1;rw [show (k tags).depth u x=_ from separate_depth model n _ x]
    exact sum_congr rfl (fun i _ => (rest_ok (mode tags) (x i)).2)

def marks (x : Input) := (flag x).toNat+fee true x
theorem mark_code : ∀x,marks x=(![0,2,4] : Fin 3→ℕ) (cat x) := by decide
theorem mark_moment : (∑x,μ x*(2:ℝ)^(marks x))=16/7 := by
  simp_rw [mark_code]
  rw [show (∑x,μ x*(2:ℝ)^((![0,2,4] : Fin 3→ℕ) (cat x)))=_ from category _ (fun i => (2:ℝ)^((![0,2,4] : Fin 3→ℕ) i))]
  norm_num [Fin.sum_univ_succ,Tagged.base]
theorem even_moment : (∑x,μ x*(2:ℝ)^(128*even x))=ε*2^128+(1-ε) := by
  have g := grouped Tagged.base (fun _ b => (2:ℝ)^(128*(!b).toNat))
  simpa [even,μ,Bool.toNat,←sum_mul,show (∑i,Tagged.base i)=1 by norm_num [Fin.sum_univ_succ,Tagged.base]] using g
theorem extra_le : ∀ x,extra false x≤2*(flag x).toNat+even x := by decide
theorem slow_marks (n : ℕ) (x : Fin n→Input) (slow : (7/3:ℝ)*n<((scan n).depth (copies model (Fin n)).test x:ℝ)) :
    n<∑i,128*even (x i) ∨ 511*n<256*∑i,marks (x i) := by
  let h := ∑i,(flag (x i)).toNat
  have slow' : 7*n<3*(n+∑i,extra (mode (fun j => flag (x j))) (x i)) := by
    apply (Nat.cast_lt (α:=ℝ)).mp;rw [(scan_ok n x).2] at slow;push_cast at slow ⊢;linarith
  by_cases sm : 509*n<768*h
  · right
    have m : mode (fun j => flag (x j))=true := decide_eq_true sm
    rw [m] at slow';simp only [extra,ite_true,Bool.true_eq] at slow'
    simp only [marks,sum_add_distrib]
    change 511*n<256*(h+∑i,fee true (x i));omega
  · left
    have m : mode (fun j => flag (x j))=false := decide_eq_false sm
    rw [m] at slow'
    have v := sum_le_sum (s:=univ) (fun i _ => extra_le (x i))
    rw [sum_add_distrib,←mul_sum] at v
    rw [←mul_sum]
    change (∑i,extra false (x i))≤2*h+∑i,even (x i) at v;omega
end QueryDiscount.BooleanGadget
