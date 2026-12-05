import QueryFairLaw
namespace QueryDiscount.Fair
open Finset
open scoped BigOperators
def flag (x : X) := test 4 x
noncomputable def model : Model X Q Bool := ⟨μ,fun x => (mu_pos x).le,test,fun x z => decide (ans x=z)⟩
noncomputable def tagModel : Model X Q Bool := ⟨μ,fun x => (mu_pos x).le,test,fun x b => decide (flag x=b)⟩
def probe : Tree Q Bool := .ask 4 (.leaf true) (.leaf false)
def hard (r : Bool) : Tree Q Bool :=
  if r then .ask 2 (.ask 3 (.leaf false) (.ask 1 (.leaf true) (.ask 0 (.leaf false) (.leaf true))))
    (.ask 1 (.ask 3 (.leaf false) (.ask 0 (.leaf true) (.leaf false))) (.leaf true))
  else .ask 0 (.ask 1 (.ask 3 (.leaf false) (.leaf true)) (.ask 2 (.leaf false) (.leaf true)))
    (.ask 2 (.ask 3 (.leaf false) (.leaf true)) (.ask 1 (.leaf false) (.leaf true)))
def rest (r h : Bool) : Tree Q Bool := if h then hard r else .leaf false
def extra (r : Bool) (x : X) := (rest r (flag x)).depth test x
theorem rest_ok : ∀r x,(rest r (flag x)).output test x=ans x ∧ (rest r (flag x)).depth test x=extra r x := by decide
theorem probe_ok : ∀x,probe.output test x=flag x ∧ probe.depth test x=1 := by decide

def mode {n} (tags : Fin n→Bool) := decide (26*n<9*∑ i,3*(tags i).toNat)
def scan (n : ℕ) : Tree (Fin n×Q) (Fin n→Bool) :=
  (separate n (fun _ => probe)).substitute id (fun tags => separate n (fun i => rest (mode tags) (tags i)))

theorem scan_ok (n : ℕ) (x : Fin n→X) :
    (scan n).output (copies model (Fin n)).test x=(fun i => ans (x i)) ∧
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

def safeCost (x : X) := 3*(flag x).toNat
theorem safe : ∀x,extra false x=safeCost x := by decide
theorem risk_le : ∀x,extra true x≤4 := by decide
def momentNum (x : X) := 2^(safeCost x)*3^(extra true x)*2^(4-extra true x)
theorem finite_moment : ∑x,momentNum x=6880 := by decide
noncomputable def weight (x : X) := (2:ℝ)^(safeCost x)*(3/2:ℝ)^(extra true x)
theorem moment : ∑x,μ x*weight x=215/16 := by
  have one (x : X) : μ x*weight x=(momentNum x:ℝ)/512 := by
    unfold μ weight momentNum
    have r := risk_le x
    generalize extra true x=q at *;interval_cases q <;> push_cast <;> ring
  simp_rw [one];rw [←sum_div,←Nat.cast_sum,finite_moment];norm_num
theorem slow (n : ℕ) (x : Fin n→X) (hi : (35/9:ℝ)*n<((scan n).depth (copies model (Fin n)).test x:ℝ)) :
    26*n<9*∑i,safeCost (x i) ∧ 26*n<9*∑i,extra true (x i) := by
  have h : 26*n<9*(∑i,extra (mode (fun j => flag (x j))) (x i)) := by
    apply (Nat.cast_lt (α:=ℝ)).mp;rw [(scan_ok n x).2] at hi;push_cast at hi ⊢;linarith
  by_cases sm : 26*n<9*∑i,safeCost (x i)
  · have m : mode (fun j => flag (x j))=true := decide_eq_true sm
    exact ⟨sm,by simpa only [m] using h⟩
  · have m : mode (fun j => flag (x j))=false := decide_eq_false sm
    exact False.elim (sm (by simpa only [m,safe] using h))
noncomputable def scale : ℝ := 9/215
theorem tilt_price {n a b : ℕ} (u : 26*n≤9*a) (v : 26*n≤9*b) :
    1≤scale^n*((2:ℝ)^a*(3/2:ℝ)^b) := by
  have p : 0<scale := by norm_num [scale]
  have base : (1:ℝ)≤scale^9*3^26 := by norm_num [scale]
  have prod : (3:ℝ)^(26*n)=(2:ℝ)^(26*n)*(3/2:ℝ)^(26*n) := by rw [←mul_pow];norm_num
  have g : 1≤(scale^n*((2:ℝ)^a*(3/2:ℝ)^b))^9 := calc
    _ ≤ (scale^9*(3:ℝ)^26)^n := one_le_pow₀ base
    _ = scale^(9*n)*(3:ℝ)^(26*n) := by rw [mul_pow,pow_mul,pow_mul]
    _ ≤ scale^(9*n)*((2:ℝ)^(9*a)*(3/2:ℝ)^(9*b)) := by
      rw [prod];gcongr <;> norm_num
    _ = _ := by simp only [mul_pow,←pow_mul];rw [Nat.mul_comm n,Nat.mul_comm a,Nat.mul_comm b]
  by_contra! h;exact g.not_gt (pow_lt_one₀ (by positivity) h (by decide))
theorem interleaving_upper (n : ℕ) : 1-bestSuccess model (35/9) n≤(9/16:ℝ)^n := by
  classical
  let N := copies model (Fin n)
  let b := ⌊(35/9:ℝ)*n⌋₊
  let T := (scan n).cut (fun _ => false) b
  let prob (x : Fin n→X) := ∏i,μ (x i)
  have norm : (∑x,prob x)=1 := by dsimp [prob];rw [←Fintype.prod_sum];simp [mu_total]
  have pos (x : Fin n→X) : 0≤prob x := prod_nonneg (fun _ _ => (mu_pos _).le)
  have sp : 0<scale := by norm_num [scale]
  have wp (x : X) : 0<weight x := by unfold weight;positivity
  have tilt (x : Fin n→X) : prob x≤accepted N T x+scale^n*∏i,(μ (x i)*weight (x i)) := by
    by_cases fit : (scan n).depth N.test x≤b
    · have eq := cut_output N.test (fun _ => false) b (scan n) x fit
      rw [(scan_ok n x).1] at eq
      have valid : N.valid x (T.output N.test x)=true := by
        rw [show T.output N.test x=_ from eq];simp [N,copies,model]
      rw [accepted,if_pos valid];change prob x≤prob x+_
      apply le_add_of_nonneg_right;exact mul_nonneg (pow_nonneg sp.le _) (prod_nonneg fun i _ => mul_nonneg (mu_pos _).le (wp _).le)
    · have hi : (35/9:ℝ)*n<((scan n).depth N.test x:ℝ) := lt_of_not_ge (fun le => fit (Nat.le_floor le))
      obtain ⟨u,v⟩ := slow n x hi
      have acc : 0≤accepted N T x := by unfold accepted;split;exact N.nonneg _;exact le_rfl
      apply le_trans _ (le_add_of_nonneg_left acc)
      rw [prod_mul_distrib,mul_left_comm];unfold weight
      rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
      exact le_mul_of_one_le_right (pos x) (tilt_price u.le v.le)
  have all := sum_le_sum (s:=univ) (fun x _ => tilt x)
  rw [norm,sum_add_distrib,←mul_sum,←Fintype.prod_sum (fun _ : Fin n => fun y : X => μ y*weight y)] at all
  simp only [moment,prod_const,card_univ,Fintype.card_fin,←mul_pow,show scale*(215/16)=9/16 by norm_num [scale]] at all
  have cap (x) : (T.depth N.test x:ℝ)≤(35/9:ℝ)*n := (Nat.cast_le.mpr (cut_depth _ _ _ _ _)).trans (Nat.floor_le (by positivity))
  have mem : (∑ x,accepted N T x) ∈ achievable model (35/9) n := by
    refine ⟨T, cap,?_⟩;simp [successMass,blocks,N]
  have upper := le_csSup (upper_one model mu_total _ _) mem
  dsimp [bestSuccess];linarith
#print axioms interleaving_upper
end QueryDiscount.Fair
