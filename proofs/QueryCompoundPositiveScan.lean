import QueryCompoundPositive
namespace QueryDiscount.Positive
open Finset Faces
open scoped BigOperators

def scan (s : Bool) : Tree Bool Bool := .ask s (.leaf true) (.ask (!s) (.leaf true) (.leaf false))
def saved (s : Bool) (x : X) : ℕ := if x=some s then 1 else 0
def totalSaved {n} (s : Bool) (x : Raw n) := ∑i,saved s (x i)
def knownScan (n b : ℕ) (s : Bool) := (separate n (fun _ => scan s)).cut (fun _ => false) b

theorem local_scan (s : Bool) (x : X) :
    (scan s).output M.test x=x.isSome ∧ (scan s).depth M.test x+saved s x=2 := by
  cases s <;> cases x with
  | none => decide
  | some a => cases a <;> decide

theorem fits_scan (n b : ℕ) (s : Bool) (x : Raw n) : (knownScan n b s).depth rawProbe x≤b :=
  cut_depth .. 

theorem risk_scan (n b : ℕ) (s : Bool) (x : Raw n) (enough : 2*n≤b+totalSaved s x) :
    (knownScan n b s).output rawProbe x=fun i => (x i).isSome := by
  let T := separate n (fun _ => scan s)
  have length : T.depth rawProbe x+totalSaved s x=2*n := by
    change (separate n _).depth (copies M (Fin n)).test x + _=_
    rw [separate_depth,totalSaved,←sum_add_distrib]
    simp [(local_scan s _).2,Nat.mul_comm]
  have yes := cut_output rawProbe (fun _ : Fin n => false) b T x (by omega)
  change (T.cut _ b).output rawProbe x=_
  rw [yes]
  change (separate n _).output (copies M (Fin n)).test x=_
  rw [separate_output]
  funext i;exact (local_scan ..).1

noncomputable def price (s : Bool) (x : X) : ℝ := (11/10)*(1/16)^saved s x

theorem tilted {n} (s : Bool) (x : Raw n) (small : 32*totalSaved s x≤n) :
    1≤∏i,price s (x i) := by
  unfold price
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum]
  change 1≤(11/10:ℝ)^n*(1/16)^totalSaved s x
  rw [one_div_pow,one_div,←div_eq_mul_inv]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [one_mul]
  calc
    (16:ℝ)^totalSaved s x ≤ ((11/10:ℝ)^32)^totalSaved s x := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    _ = (11/10:ℝ)^(32*totalSaved s x) := (pow_mul ..).symm
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) small

theorem moment (s : Bool) (n : ℕ) :
    (∑x : Raw n,word (side s) x * ∏i,price s (x i))=((11/10:ℝ)*(121/256))^n := by
  have loc : ∑x : X,side s x*price s x=(11/10)*(121/256) := by
    cases s <;> norm_num [side,price,saved,Fintype.sum_option,Fintype.sum_bool]
  simp_rw [word,←prod_mul_distrib]
  calc
    _ = ∑x∈Fintype.piFinset (fun _ : Fin n => (univ:Finset X)),∏i,side s (x i)*price s (x i) := by simp
    _ = ∏_i : Fin n,∑x : X,side s x*price s x := (prod_univ_sum (fun _ : Fin n => (univ:Finset X)) (fun (_ : Fin n) (x : X) => side s x*price s x)).symm
    _ = _ := by simp [loc]

theorem known_upper (n b : ℕ) (s : Bool) (cap : 63*n <32*(b+1)) :
    risk (side s) (knownScan n b s)≤(21/40:ℝ)^n := by
  apply le_trans (b:=((11/10:ℝ)*(121/256))^n)
  · rw [←moment s n];unfold risk
    apply sum_le_sum;intro x _
    have w : 0≤word (side s) x := by
      apply prod_nonneg;intro i _;unfold side;split <;> norm_num <;> split <;> norm_num
    apply mul_le_mul_of_nonneg_left _ w
    by_cases h : 2*n≤b+totalSaved s x
    · simp [risk_scan n b s x h]
      apply prod_nonneg;intro i _;unfold price;positivity
    · have low := tilted s x (by omega)
      split <;> linarith
  · exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

theorem separated {n : ℕ} (hn : 0<n) (t : ℝ) (lo : 63/32≤t) (hi : t<2) :
    (∀s : Bool,∃T : Solver n,(∀x,T.depth rawProbe x≤⌊t*n⌋₊) ∧ risk (side s) T≤(21/40:ℝ)^n) ∧
    ∀A : Lottery (Queries n) (Data n),
      (∀i∈A.coins,∀x,(A.policy i).depth rawProbe x≤⌊t*n⌋₊) →
      (1/4:ℝ)*(9/16)^n≤max (A.mean (risk (side false))) (A.mean (risk (side true))) := by
  have tp : 0≤t*(n:ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
  have lo' : 63*n<32*(⌊t*n⌋₊+1) := by
    apply (Nat.cast_lt (α:=ℝ)).mp;push_cast
    have le := mul_le_mul_of_nonneg_right lo (Nat.cast_nonneg n)
    linarith [Nat.lt_floor_add_one (t*n)]
  have hi' : ⌊t*n⌋₊<2*n := by
    apply (Nat.floor_lt tp).2;push_cast
    exact mul_lt_mul_of_pos_right hi (Nat.cast_pos.mpr hn)
  exact ⟨fun s => ⟨_,fits_scan n _ s,known_upper n _ s lo'⟩,fun A h => common_lower A h hi'⟩

#print axioms separated
end QueryDiscount.Positive
