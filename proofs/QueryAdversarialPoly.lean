import QueryAdversarialLower
namespace QueryDiscount.Histogram
open Finset
open scoped BigOperators
theorem polynomial_prices (a D X : ℕ) (ap : 0<a) {t : ℝ} (tp : 0<t) :
    ∃ C : ℝ,∃ e : ℕ,0<C ∧ ∀ n : ℕ,∃ δ K : ℝ,
      0<δ ∧ δ≤1 ∧ 0≤K ∧ 1<(δ/a)*Real.exp (K*t) ∧
      1≤2*(1-δ)^n ∧
      2*((n+1:ℝ)^a*((1+((a:ℝ)+1)/(δ/a))^a*Real.exp (K*(a:ℝ)*D)))^X*(n+1:ℝ)^a ≤
        C*(n+1:ℝ)^e := by
  let b := ⌈((a:ℝ)*D)/t⌉₊
  let F : ℝ := 1+2*((a:ℝ)+1)*a
  let C := (F^a*(4*(a:ℝ))^b)^X
  have ar : (0:ℝ)<a := Nat.cast_pos.mpr ap
  have one : (1:ℝ)≤a := by exact_mod_cast ap
  have cp : 0<C := by dsimp [C,F];positivity
  refine ⟨2*C,(2*a+b)*X+a,mul_pos (by norm_num) cp,?_⟩;intro n
  let N := (n+1:ℝ)
  let δ := 1/(2*N)
  let L := 4*(a:ℝ)*N
  let K := Real.log L/t
  have nr : 1≤N := by dsimp [N];linarith [Nat.cast_nonneg (α:=ℝ) n]
  have np : 0<N := zero_lt_one.trans_le nr
  have l1 : 1≤L := by dsimp [L];nlinarith [mul_le_mul one nr (by norm_num : (0:ℝ)≤1) ar.le]
  have lp : 0<L := zero_lt_one.trans_le l1
  have dpos : 0<δ := by dsimp [δ];positivity
  have dsmall : δ≤1 := (div_le_iff₀ (by positivity : 0<2*N)).mpr (by linarith)
  have kt : K*t = Real.log L := div_mul_cancel₀ _ tp.ne'
  have kg : 0≤K := div_nonneg (Real.log_nonneg l1) tp.le
  have price : (δ/a)*Real.exp (K*t)=2 := by rw [kt,Real.exp_log lp];dsimp [δ,L];field_simp;ring
  have bern : 1≤2*(1-δ)^n := by
    have le := one_add_mul_le_pow (a:=-δ) (by linarith) n
    have less : (n:ℝ)*δ≤1/2 := by
      dsimp [δ];rw [mul_one_div];apply (div_le_iff₀ (by positivity : 0<2*N)).mpr
      dsimp [N];linarith
    simpa only [sub_eq_add_neg] using (show 1≤2*(1 + -δ)^n by nlinarith)
  refine ⟨δ,K,dpos,dsmall,kg,by rw [price];norm_num,bern,?_⟩
  have be : ((a:ℝ)*D)/t≤b := Nat.le_ceil _
  have exponent : Real.exp (K*(a:ℝ)*D)≤L^b := by
    rw [←Real.exp_log lp,←Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    dsimp [K]
    calc
      _ = Real.log L*(((a:ℝ)*D)/t) := by ring
      _ ≤ Real.log L*b := mul_le_mul_of_nonneg_left be (Real.log_nonneg l1)
      _ = _ := by ring
  have prim : 1+((a:ℝ)+1)/(δ/a) ≤ F*N := by
    have eq : ((a:ℝ)+1)/(δ/a)=2*((a:ℝ)+1)*a*N := by dsimp [δ];field_simp <;> ring
    rw [eq];dsimp [F];nlinarith
  have ep : N^a*((1+((a:ℝ)+1)/(δ/a))^a*Real.exp (K*(a:ℝ)*D)) ≤
      (F^a*(4*(a:ℝ))^b)*N^(2*a+b) := by
    have le := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) prim a)
      exponent (Real.exp_nonneg _) (by dsimp [F];positivity)) (pow_nonneg np.le a)
    apply le.trans_eq
    dsimp [L];rw [mul_pow,mul_pow,pow_add,show 2*a=a+a by omega,pow_add];ring
  have le := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ep X) (pow_nonneg np.le a)
  change 2*_^X*N^a ≤ (2*C)*N^_
  calc
    _ = 2*((N^a*((1+((a:ℝ)+1)/(δ/a))^a*Real.exp (K*(a:ℝ)*D)))^X*N^a) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left le (by norm_num : (0:ℝ)≤2)
    _ = _ := by dsimp [C];rw [mul_pow,pow_add,pow_mul];ring

variable {X Q Z R : Type} [Fintype X] [Nonempty X] [Fintype R] [Nonempty R]
theorem positive_budget_lower (M : Model X Q Z) (A : R→Tree Q Z) (z : Z)
    (guess : (x : X)→ ok (validity M A x)) (dg : ∀x,visits M A x (guess x).val=0)
    (D : ℕ) (maxd : ∀x j,visits M A x j≤D) {t H : ℝ} (tp : 0<t) (Hp : 0≤H)
    (hard : ∀s,0≤s → ∃ q ∈ stdSimplex ℝ R,∀ x,H≤atom (coeff M A) (rates M A t) q s x) :
    ∃ C : ℝ,∃ e : ℕ,0<C ∧ ∀ n : ℕ,0<n → H^n ≤ C*(n+1:ℝ)^e*
       sSup (guaranteedBudget (copies M (Fin n)) ⌊t*n⌋₊) := by
  classical
  obtain ⟨C,e,cp,price⟩ := polynomial_prices (Fintype.card R) D (Fintype.card X) Fintype.card_pos tp
  refine ⟨C,e,cp,?_⟩;intro n np
  obtain ⟨δ,K,dp,dl,kp,high,bern,poly⟩ := price n
  obtain ⟨B,bd,uniform⟩ := finite_budget_lower M A z guess dg D maxd n np t H δ K Hp dp dl kp high hard
  let T := 2*((n+1:ℝ)^(Fintype.card R)*((1+((Fintype.card R:ℝ)+1)/(δ/Fintype.card R))^(Fintype.card R)*
    Real.exp (K*(Fintype.card R:ℝ)*D)))^(Fintype.card X)*(n+1:ℝ)^(Fintype.card R)
  have Tpos : 0<T := by
    dsimp [T]
    have hp : (0:ℝ)<Fintype.card R := by exact_mod_cast Fintype.card_pos (α:=R)
    positivity
  have guaranteed : H^n/T ∈ guaranteedBudget (copies M (Fin n)) ⌊t*n⌋₊ := by
    refine ⟨B,bd,?_⟩;intro x
    apply (div_le_iff₀ Tpos).mpr
    have le := mul_le_mul_of_nonneg_right bern (pow_nonneg Hp n)
    have two := mul_le_mul_of_nonneg_left (uniform x) (by norm_num : (0:ℝ)≤2)
    rw [mul_pow] at two
    dsimp [T];nlinarith only [le,two]
  have ub := le_csSup (budget_ceiling _ _) guaranteed
  have non : 0≤sSup (guaranteedBudget (copies M (Fin n)) ⌊t*n⌋₊) :=
    (div_nonneg (pow_nonneg Hp n) Tpos.le).trans ub
  calc
    _ ≤ sSup (guaranteedBudget (copies M (Fin n)) ⌊t*n⌋₊)*T := (div_le_iff₀ Tpos).mp ub
    _ ≤ _ := by rw [mul_comm];exact mul_le_mul_of_nonneg_right poly non
#print axioms positive_budget_lower
end QueryDiscount.Histogram
