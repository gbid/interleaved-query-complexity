import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

namespace QueryTypes
open Finset
open scoped BigOperators Nat
noncomputable def factor (a : ℝ) (k : ℕ) := a^k / (k.factorial:ℝ)

theorem factor_step (a : ℝ) (k : ℕ) : factor a (k+1) * ((k:ℝ)+1) = factor a k*a := by
  simp only [factor,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_succ]
  field_simp

theorem factor_peak {a : ℝ} (pos : 0 ≤ a) (k : ℕ) : factor a k ≤ factor a ⌊a⌋₊ := by
  have non (j : ℕ) : 0 ≤ factor a j := by unfold factor;positivity
  have rise (i : ℕ) (h : i+1 ≤ ⌊a⌋₊) : factor a i ≤ factor a (i+1) := by
    have le : (i:ℝ)+1 ≤ a := by exact_mod_cast (Nat.cast_le.mpr h).trans (Nat.floor_le pos)
    have step := factor_step a i
    nlinarith [mul_nonneg (non i) (sub_nonneg.mpr le)]
  have fall (i : ℕ) (h : ⌊a⌋₊ ≤ i) : factor a (i+1) ≤ factor a i := by
    have lt := Nat.lt_floor_add_one a
    have hi : (⌊a⌋₊:ℝ) ≤ i := Nat.cast_le.mpr h
    have step := factor_step a i
    nlinarith [mul_nonneg (non i) (show 0≤(i:ℝ)+1-a by linarith)]
  rcases le_total k ⌊a⌋₊ with le|le
  · have all (n : ℕ) : ∀ k ≤ n,n ≤ ⌊a⌋₊ → factor a k ≤ factor a n := by
      induction n with
      | zero => intro k hk _;simp_all
      | succ n ih =>
        intro k hk hn
        rcases hk.lt_or_eq with lt|rfl
        · exact (ih k (by omega) (by omega)).trans (rise n hn)
        · exact le_rfl
    exact all _ k le le_rfl
  · induction k,le using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (fall i hi).trans ih

theorem factor_bump {a p : ℝ} (pa : 0<p) (bound : p≤a) (D r : ℕ) (rd : r≤D) :
    factor a ⌊a⌋₊ ≤ (1+(D+1:ℝ)/p)^r * factor a (⌊a⌋₊+r) := by
  let C := 1+(D+1:ℝ)/p
  have ap := pa.trans_le bound
  have cp : 0 ≤ C := by dsimp [C];positivity
  induction r with
  | zero => simp
  | succ r ih =>
    have prev := ih (by omega)
    have floor := Nat.floor_le ap.le
    have rle : (r:ℝ) ≤ D := Nat.cast_le.mpr (by omega)
    have pc : (D+1:ℝ)/p*p = D+1 := div_mul_cancel₀ _ pa.ne'
    have ule := mul_le_mul_of_nonneg_left bound (show 0 ≤ (D+1:ℝ)/p by positivity)
    have coef : ((⌊a⌋₊+r:ℕ):ℝ)+1 ≤ C*a := by dsimp [C];push_cast; nlinarith
    have fpos : 0 ≤ factor a (⌊a⌋₊+r+1) := by unfold factor;positivity
    have step := factor_step a (⌊a⌋₊+r)
    have ratio : factor a (⌊a⌋₊+r) ≤ C*factor a (⌊a⌋₊+r+1) := by
      nlinarith [mul_le_mul_of_nonneg_right coef fpos]
    change factor a ⌊a⌋₊ ≤ C^(r+1)*factor a (⌊a⌋₊+r+1)
    rw [pow_succ,mul_assoc]
    exact prev.trans (mul_le_mul_of_nonneg_left ratio (pow_nonneg cp _))

variable {I : Type} [Fintype I] [DecidableEq I]
noncomputable def atomMass (p : I → ℝ) (k : I → ℕ) := (Nat.multinomial univ k : ℝ)*∏ i,p i^k i

theorem mass_factor (p : I → ℝ) {k : I → ℕ} (n : ℕ) (total : ∑ i,k i = n) :
    atomMass p k * (n:ℝ)^n = (n.factorial:ℝ)*∏ i,factor (n*p i) (k i) := by
  classical
  have spec := Nat.multinomial_spec univ k
  rw [total] at spec
  have spec' : (∏ i,((k i).factorial:ℝ))*(Nat.multinomial univ k:ℝ) = n.factorial := by exact_mod_cast spec
  have ne : (∏ i,((k i).factorial:ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr (by intros;positivity)
  simp only [factor,prod_div_distrib,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,total,atomMass]
  rw [←spec']; field_simp

#print axioms factor_peak
#print axioms mass_factor
end QueryTypes
