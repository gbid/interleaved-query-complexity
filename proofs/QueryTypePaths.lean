import QueryRound
import Mathlib.Algebra.Polynomial.Coeff
namespace QueryTypes
open Finset Polynomial
open scoped BigOperators Polynomial
variable {I : Type} [Fintype I] [DecidableEq I]

theorem mono_prod {J : Type} (S : Finset J) (e : J → ℕ) (b : J → ℝ) :
    (∏ j ∈ S,Polynomial.monomial (e j) (b j)) = Polynomial.monomial (∑j∈S,e j) (∏j∈S,b j) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j s h ih => simp [h,ih,Polynomial.monomial_mul_monomial]

theorem type_cost_mass (p : I → ℝ) (pos : ∀ i,0 ≤ p i) (d : I → ℕ) (n : ℕ)
    (k : I → ℕ) (total : ∑ i,k i=n) :
    atomMass p k ≤ ∑ x : Fin n → I, if (∑ i,d (x i)) = ∑ i,d i*k i then ∏ i,p (x i) else 0 := by
  classical
  let f (i : I) := Polynomial.monomial (d i) (p i)
  let K := ∑ i,d i*k i
  have E : (∑ i,f i)^n = ∑ l ∈ piAntidiag (univ:Finset I) n,
      Polynomial.monomial (∑ i,d i*l i) (atomMass p l) := by
    rw [sum_pow_eq_sum_piAntidiag]
    apply sum_congr rfl;intro l _
    simp only [f,Polynomial.monomial_pow,mono_prod]
    rw [←map_natCast (Polynomial.C : ℝ →+* ℝ[X]) (Nat.multinomial univ l),Polynomial.C_mul_monomial,atomMass]
  have F : (∑ i,f i)^n = ∑ x : Fin n → I,Polynomial.monomial (∑ i,d (x i)) (∏ i,p (x i)) := by
    rw [sum_pow'];simp only [Fintype.piFinset_univ]
    apply sum_congr rfl;intro x _;exact mono_prod _ _ _
  have eq := congrArg (fun P : ℝ[X] => P.coeff K) (E.symm.trans F)
  simp only [finsetSum_coeff,Polynomial.coeff_monomial] at eq
  change atomMass p k ≤ ∑ x : Fin n → I, if (∑ i,d (x i))=K then ∏ i,p (x i) else 0
  rw [←eq]
  have mem : k ∈ piAntidiag (univ:Finset I) n := mem_piAntidiag.mpr ⟨total,fun _ _ => mem_univ _⟩
  have lower := single_le_sum (s:=piAntidiag (univ:Finset I) n)
    (f:=fun l => if (∑ i,d i*l i)=K then atomMass p l else 0)
    (fun l _ => by split <;> first | exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => pow_nonneg (pos i) _) | exact le_rfl) mem
  simpa [K] using lower

theorem undo_tilt (p a : I → ℝ) (d : I → ℕ) (s V : ℝ) (rel : ∀ i,a i = V*Real.exp (s*d i)*p i)
    (k : I → ℕ) (n : ℕ) (total : ∑ i,k i = n) :
    atomMass a k = V^n*Real.exp (s*(∑ i,(k i:ℝ)*d i))*atomMass p k := by
  unfold atomMass
  simp_rw [rel,mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,total,←Real.exp_nat_mul,←Real.exp_sum]
  have eq : (∑ i,(k i:ℝ)*(s*d i)) = s*∑ i,(k i:ℝ)*d i := by
    rw [mul_sum];apply sum_congr rfl;intro _ _;ring
  rw [eq];ring

open Classical in
theorem iid_tilted_lower_uniform (p a : I → ℝ) (pos : ∀ i,0<p i) (norm : ∑ i,p i = 1)
    (d : I → ℕ) (j : I) (least : ∀ i,d j ≤ d i) (t s V : ℝ) (sp : 0 ≤ s) (vp : 0 ≤ V)
    (rel : ∀ i,a i = V*Real.exp (s*d i)*p i) (avg : ∑ i,p i*d i ≤ t)
    (active : s=0 ∨ ∑ i,p i*d i=t) :
    ∀ n : ℕ, 0<n →
      (V*Real.exp (s*t))^n ≤ (n+1:ℝ)^(Fintype.card I)*((1+((Fintype.card I:ℝ)+1)/p j)^(Fintype.card I)*Real.exp (s*∑ i,(d i:ℝ)))*
        ∑ x : Fin n → I, if (∑ i,(d (x i):ℝ)) ≤ t*n then ∏ i,a (x i) else 0 := by
  classical
  let C := (1+((Fintype.card I:ℝ)+1)/p j)^(Fintype.card I)
  have cp : 0<C := by dsimp [C];positivity [pos j]
  have h := rounded_type_uniform p pos norm d j least
  let D : ℝ := ∑ i,(d i:ℝ)
  intro n np
  obtain ⟨k,kt,ku,kl,km⟩ := h n np
  let K : ℝ := ∑ i,(k i:ℝ)*d i
  have budget : K ≤ t*n := ku.trans (by nlinarith [mul_le_mul_of_nonneg_left avg (Nat.cast_nonneg n)])
  have lower : s*(t*n) ≤ s*K+s*D := by
    rcases active with rfl|e
    · simp
    · rw [e] at kl;dsimp [K,D]; nlinarith [mul_le_mul_of_nonneg_left kl sp]
  have an (i : I) : 0 ≤ a i := by rw [rel];positivity [pos i]
  have physical := type_cost_mass a an d n k kt
  have le : atomMass a k ≤ ∑ x : Fin n → I, if (∑ i,(d (x i):ℝ)) ≤ t*n then ∏ i,a (x i) else 0 := by
    apply physical.trans;apply sum_le_sum;intro x _
    by_cases e : (∑ i,d (x i))=∑ i,d i*k i
    · have eq : (∑ i,(d (x i):ℝ)) = K := by
        dsimp [K]; rw [←Nat.cast_sum,e,Nat.cast_sum];push_cast;apply sum_congr rfl;intro _ _;ring
      simp [e,eq.trans_le budget]
    · simp only [e,ite_false];split <;> first | exact prod_nonneg (fun i _ => an _) | exact le_rfl
  have shift : Real.exp (s*t)^n ≤ Real.exp (s*K)*Real.exp (s*D) := by
    rw [←Real.exp_nat_mul,←Real.exp_add];apply Real.exp_le_exp.mpr; nlinarith
  have re := undo_tilt p a d s V rel k n kt
  change atomMass a k = V^n * Real.exp (s*K) * atomMass p k at re
  have mpos : 0 ≤ atomMass p k := mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => pow_nonneg (pos i).le _)
  let F : ℝ := (n+1:ℝ)^(Fintype.card I)*C
  have fp : 0≤F := mul_nonneg (by positivity) cp.le
  calc
    _ = V^n * Real.exp (s*t)^n := mul_pow _ _ _
    _ ≤ V^n*(Real.exp (s*K)*Real.exp (s*D)) := mul_le_mul_of_nonneg_left shift (pow_nonneg vp _)
    _ ≤ V^n*(Real.exp (s*K)*Real.exp (s*D))*(F*atomMass p k) :=
      le_mul_of_one_le_right (by positivity) km
    _ = F*Real.exp (s*D)*atomMass a k := by rw [re];ring
    _ ≤ F*Real.exp (s*D)*_ := mul_le_mul_of_nonneg_left le (mul_nonneg fp (Real.exp_nonneg _))
    _ = _ := by dsimp [F];ring

open Classical in
theorem iid_tilted_lower (p a : I → ℝ) (pos : ∀ i,0<p i) (norm : ∑ i,p i = 1)
    (d : I → ℕ) (j : I) (least : ∀ i,d j ≤ d i) (t s V : ℝ) (sp : 0 ≤ s) (vp : 0 ≤ V)
    (rel : ∀ i,a i = V*Real.exp (s*d i)*p i) (avg : ∑ i,p i*d i ≤ t)
    (active : s=0 ∨ ∑ i,p i*d i=t) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 0<n →
      (V*Real.exp (s*t))^n ≤ (n+1:ℝ)^(Fintype.card I)*C*
        ∑ x : Fin n → I, if (∑ i,(d (x i):ℝ)) ≤ t*n then ∏ i,a (x i) else 0 := by
  let C := (1+((Fintype.card I:ℝ)+1)/p j)^(Fintype.card I)*Real.exp (s*∑ i,(d i:ℝ))
  have cp : 0<C := by dsimp [C];positivity [pos j]
  exact ⟨C,cp,iid_tilted_lower_uniform p a pos norm d j least t s V sp vp rel avg active⟩

#print axioms iid_tilted_lower_uniform
#print axioms type_cost_mass
#print axioms iid_tilted_lower
end QueryTypes
