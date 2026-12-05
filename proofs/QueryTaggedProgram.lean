import QueryTaggedLaw
import QueryExponentBounds
namespace QueryDiscount.Tagged
open Finset
open scoped BigOperators
noncomputable def model : Model Input Q Out := ⟨μ,fun x => (mu_pos x).le,test,fun x z => decide (answer x=z)⟩
noncomputable def tagModel : Model Input Q Bool := ⟨μ,fun x => (mu_pos x).le,test,fun x b => decide (flag x=b)⟩
def probe : Tree Q Bool := .ask 0 (.leaf true) (.leaf false)
def rest (r h : Bool) : Tree Q Out :=
  if !h then .leaf 0 else
    if r then .ask 3 (.leaf 2) (.ask 1 (.ask 2 (.leaf 1) (.leaf 2)) (.ask 2 (.leaf 2) (.leaf 1)))
    else .ask 1 (.ask 2 (.leaf 1) (.leaf 2)) (.ask 2 (.leaf 2) (.leaf 1))
theorem rest_ok : ∀r x,(rest r (flag x)).output test x=answer x ∧ (rest r (flag x)).depth test x=cost r x := by decide
theorem probe_ok : ∀x,probe.output test x=flag x ∧ probe.depth test x=1 := by decide

def mode {n} (tags : Fin n→Bool) := decide (4*n<3*(2*∑ i,(tags i).toNat))
def scan (n : ℕ) : Tree (Fin n×Q) (Fin n→Out) :=
  (separate n (fun _ => probe)).substitute id (fun tags => separate n (fun i => rest (mode tags) (tags i)))

theorem scan_ok (n : ℕ) (x : Fin n→Input) :
    (scan n).output (copies model (Fin n)).test x=(fun i => answer (x i)) ∧
    (scan n).depth (copies model (Fin n)).test x=n+∑i,cost (mode (fun j => flag (x j))) (x i) := by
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

def marks (x : Input) := (flag x).toNat+cost true x
theorem safe_twice : ∀x,cost false x=2*(flag x).toNat := by decide
theorem mark_moment : (∑x,μ x*(2:ℝ)^(marks x))=16/7 := by
  let a : Fin 3→ℝ := ![1,4,16]
  have code : ∀x,(2:ℝ)^(marks x)=a (cat x) := by
    rintro ⟨b,i⟩;cases b <;> fin_cases i <;> norm_num [marks,flag,cat,cost,test,a]
  simp_rw [code];rw [show (∑x,μ x*a (cat x))=_ from law_sum base a]
  norm_num [Fin.sum_univ_succ,base,a]

theorem slow_marks (n : ℕ) (x : Fin n→Input) (slow : (7/3:ℝ)*n<((scan n).depth (copies model (Fin n)).test x:ℝ)) :
    2*n<∑ i,marks (x i) := by
  rw [(scan_ok n x).2,Nat.cast_add] at slow
  let h := ∑i,(flag (x i)).toNat
  have sm : 4*n<3*(2*h) := by
    by_contra! no
    have m : mode (fun j => flag (x j))=false := by exact decide_eq_false (not_lt.mpr no)
    simp_rw [m,safe_twice,←mul_sum] at slow
    change (7/3:ℝ)*n<(n:ℝ)+((2*h:ℕ):ℝ) at slow
    have v := Nat.cast_le (α:=ℝ).mpr no
    push_cast at slow v;linarith
  have m : mode (fun j => flag (x j))=true := decide_eq_true sm
  rw [m] at slow
  simp only [marks,sum_add_distrib]
  change 2*n<h+∑ i,cost true (x i)
  apply (Nat.cast_lt (α:=ℝ)).mp;push_cast
  have v := (Nat.cast_lt (α:=ℝ)).mpr sm
  push_cast at v slow;linarith

theorem interleaving_upper (n : ℕ) :
    1-bestSuccess model (7/3) n≤(4/7:ℝ)^n := by
  classical
  let N := copies model (Fin n)
  let b := ⌊(7/3:ℝ)*n⌋₊
  let T := (scan n).cut (fun _ => 0) b
  let prob (x : Fin n→Input) := ∏ i,μ (x i)
  have norm : (∑x,prob x)=1 := by dsimp [prob];rw [←Fintype.prod_sum];simp [mu_total]
  have pos (x : Fin n→Input) : 0≤prob x := prod_nonneg (fun _ _ => (mu_pos _).le)
  have tilt (x : Fin n→Input) : prob x≤accepted N T x+(4:ℝ)⁻¹^n*∏ i,(μ (x i)*(2:ℝ)^marks (x i)) := by
    by_cases fit : (scan n).depth N.test x≤b
    · have eq := cut_output N.test (fun _ => 0) b (scan n) x fit
      rw [(scan_ok n x).1] at eq
      have valid : N.valid x (T.output N.test x)=true := by
        rw [show T.output N.test x=_ from eq];simp [N,copies,model]
      rw [accepted,if_pos valid]
      change prob x≤prob x+_
      apply le_add_of_nonneg_right; apply mul_nonneg (by positivity)
      exact prod_nonneg (fun i _ => mul_nonneg (mu_pos _).le (by positivity))
    · have slow : (7/3:ℝ)*n<((scan n).depth N.test x:ℝ) := lt_of_not_ge (fun le => fit (Nat.le_floor le))
      have mark := slow_marks n x slow
      have pow := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) mark.le
      rw [pow_mul] at pow
      have h : (4:ℝ)^n≤(2:ℝ)^(∑ i,marks (x i)) := by norm_num at pow ⊢;exact pow
      have acc : 0≤accepted N T x := by unfold accepted;split;exact N.nonneg _;exact le_rfl
      rw [prod_mul_distrib,prod_pow_eq_pow_sum]
      change prob x≤accepted N T x+((4:ℝ)⁻¹)^n*(prob x*_)
      apply le_trans _ (le_add_of_nonneg_left acc)
      rw [inv_pow,mul_left_comm,←div_eq_inv_mul]
      exact le_mul_of_one_le_right (pos x) ((one_le_div (by positivity)).mpr h)
  have all := sum_le_sum (s:=univ) (fun x _ => tilt x)
  rw [norm,sum_add_distrib,←mul_sum,←Fintype.prod_sum (fun _ : Fin n => fun y : Input => μ y*(2:ℝ)^marks y)] at all
  simp only [mark_moment,prod_const,card_univ,Fintype.card_fin,←mul_pow] at all
  have cap (x) : (T.depth N.test x:ℝ)≤(7/3:ℝ)*n := (Nat.cast_le.mpr (cut_depth _ _ _ _ _)).trans (Nat.floor_le (by positivity))
  have mem : (∑ x,accepted N T x) ∈ achievable model (7/3) n := by
    refine ⟨T, cap,?_⟩;simp [successMass,blocks,N]
  have upper := le_csSup (upper_one model mu_total _ _) mem
  norm_num at all;dsimp [bestSuccess];linarith
#print axioms interleaving_upper
end QueryDiscount.Tagged
