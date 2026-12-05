import QueryTypes
namespace QueryTypes
open Finset
open scoped BigOperators
variable {I : Type} [Fintype I] [DecidableEq I]

theorem number_types (n : ℕ) : (piAntidiag (univ:Finset I) n).card ≤ (n+1)^Fintype.card I := by
  classical
  calc
    _ ≤ (Fintype.piFinset (fun _ : I => range (n+1))).card := by
      apply card_le_card;intro k hk
      apply Fintype.mem_piFinset.mpr;intro i
      have total := (mem_piAntidiag.mp hk).1
      have le := single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (mem_univ i)
      exact mem_range.mpr (Nat.lt_succ_of_le (le.trans_eq total))
    _ = _ := by simp

theorem rounded_type_uniform (p : I → ℝ) (pos : ∀ i,0<p i) (norm : ∑ i,p i = 1)
    (d : I → ℕ) (j : I) (least : ∀ i,d j ≤ d i) :
    ∀ n : ℕ, 0<n → ∃ k : I → ℕ, ∑ i,k i = n ∧
      (∑ i,(k i:ℝ)*d i) ≤ n*(∑ i,p i*d i) ∧
      n*(∑ i,p i*d i) - (∑ i,(d i:ℝ)) ≤ ∑ i,(k i:ℝ)*d i ∧
      1 ≤ (n+1:ℝ)^(Fintype.card I)*(1+((Fintype.card I:ℝ)+1)/p j)^(Fintype.card I)*atomMass p k := by
  classical
  let D := Fintype.card I
  let F : ℝ := 1+(D+1:ℝ)/p j
  have fj : 1 ≤ F := by
    dsimp [F];have h : 0 ≤ (D+1:ℝ)/p j := by positivity [pos j]
    linarith
  intro n np
  have nr : (0:ℝ)<n := Nat.cast_pos.mpr np
  let b (i : I) := ⌊(n:ℝ)*p i⌋₊
  let r := n-∑ i,b i
  let k (i : I) := b i + if j=i then r else 0
  have bd (i : I) : (b i:ℝ) ≤ n*p i := Nat.floor_le (mul_nonneg nr.le (pos i).le)
  have bd' (i : I) : n*p i ≤ (b i:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have normalized : ∑ i,(n:ℝ)*p i = n := by rw [←mul_sum,norm,mul_one]
  have sumle : ∑ i,b i ≤ n := by
    exact_mod_cast (sum_le_sum (fun i _ => bd i)).trans_eq normalized
  have sumhi : n ≤ (∑ i,b i)+D := by
    have le := sum_le_sum (s:=univ) (fun i _ => bd' i)
    simp only [normalized,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at le
    exact_mod_cast le
  have rb : r ≤ D := by dsimp [r];omega
  have K : ∑ i,k i = n := by simp [k,r,sum_add_distrib];omega
  have nrm : (∑ i,(k i:ℝ))=n := by exact_mod_cast K
  let g (i : I) : ℝ := (d i:ℝ)-(d j:ℝ)
  have gn (i : I) : 0 ≤ g i := sub_nonneg.mpr (Nat.cast_le.mpr (least i))
  have split : (∑ i,(k i:ℝ)*d i) = (n:ℝ)*d j+∑ i,(b i:ℝ)*g i := by
    calc
      _ = ∑ i,((k i:ℝ)*d j+(k i:ℝ)*g i) := by
        apply sum_congr rfl;intro i _;dsimp [g];ring
      _ = (n:ℝ)*d j+∑ i,(k i:ℝ)*g i := by rw [sum_add_distrib,←sum_mul,nrm]
      _ = _ := by
        congr 1;apply sum_congr rfl;intro i _
        by_cases e : j=i
        · subst i;simp [g]
        · simp [k,e]
  have mean : (n:ℝ)*(∑ i,p i*d i) = (n:ℝ)*d j + ∑ i,((n:ℝ)*p i)*g i := by
    conv_rhs => rw [←normalized]
    rw [sum_mul,←sum_add_distrib,mul_sum]
    apply sum_congr rfl;intro i _;dsimp [g]
    rw [normalized];ring
  refine ⟨k,K,?_,?_,?_⟩
  · rw [split,mean]
    exact add_le_add le_rfl (sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (bd i) (gn i)))
  · rw [split,mean]
    have bound : ∑ i,((n:ℝ)*p i)*g i ≤ (∑ i,(b i:ℝ)*g i)+∑ i,(d i:ℝ) := by
      rw [←sum_add_distrib]
      apply sum_le_sum;intro i _
      have le := mul_le_mul_of_nonneg_right (bd' i) (gn i)
      dsimp [g] at le ⊢; push_cast; nlinarith
    linarith
  have all (l : I→ℕ) (hl : ∑ i,l i = n) : atomMass p l ≤ F^D * atomMass p k := by
    have pf (i : I) (a : ℕ) : 0 ≤ factor ((n:ℝ)*p i) a := by unfold factor;positivity [pos i]
    have point (i : I) : factor ((n:ℝ)*p i) (l i) ≤ (if j=i then F^D else 1)*factor ((n:ℝ)*p i) (k i) := by
      have peak := factor_peak (mul_nonneg nr.le (pos i).le) (l i)
      by_cases ji : j=i
      · subst i
        have ub : p j ≤ (n:ℝ)*p j := le_mul_of_one_le_left (pos j).le (by exact_mod_cast np)
        have bump := factor_bump (pos j) ub D r rb
        have replace := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ fj rb) (pf j (b j+r))
        simpa [k,F,b] using peak.trans (bump.trans replace)
      · simpa [k,ji,b] using peak
    have prod := prod_le_prod₀ (s:=univ) (fun i _ => pf i (l i)) (fun i _ => point i)
    rw [prod_mul_distrib,Fintype.prod_ite_eq] at prod
    apply (le_of_mul_le_mul_right ?_ (pow_pos nr n))
    rw [mass_factor p n hl,mul_assoc,mass_factor p n K]
    nlinarith [mul_le_mul_of_nonneg_left prod (Nat.cast_nonneg n.factorial)]
  have sum_one : (∑ l ∈ piAntidiag (univ:Finset I) n,atomMass p l)=1 := by
    simpa [atomMass,norm] using (sum_pow_eq_sum_piAntidiag univ p n).symm
  have le := sum_le_sum (s:=piAntidiag (univ:Finset I) n) (fun l hl => all l (mem_piAntidiag.mp hl).1)
  rw [sum_one,sum_const,nsmul_eq_mul] at le
  have nc : ((piAntidiag (univ:Finset I) n).card:ℝ) ≤ (n+1:ℝ)^D := by exact_mod_cast number_types (I:=I) n
  have pn : 0 ≤ atomMass p k := by unfold atomMass;exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun i _ => pow_nonneg (pos i).le _)
  change 1 ≤ (n+1:ℝ)^D*F^D*atomMass p k
  rw [mul_assoc];exact le.trans (mul_le_mul_of_nonneg_right nc (mul_nonneg (pow_nonneg (by linarith) D) pn))

theorem rounded_type (p : I → ℝ) (pos : ∀ i,0<p i) (norm : ∑ i,p i = 1)
    (d : I → ℕ) (j : I) (least : ∀ i,d j ≤ d i) :
    ∃ C : ℝ, 0<C ∧ ∀ n : ℕ, 0<n → ∃ k : I → ℕ, ∑ i,k i = n ∧
      (∑ i,(k i:ℝ)*d i) ≤ n*(∑ i,p i*d i) ∧
      n*(∑ i,p i*d i) - (∑ i,(d i:ℝ)) ≤ ∑ i,(k i:ℝ)*d i ∧
      1 ≤ (n+1:ℝ)^(Fintype.card I)*C*atomMass p k := by
  let C := (1+((Fintype.card I:ℝ)+1)/p j)^(Fintype.card I)
  have cp : 0<C := by dsimp [C];positivity [pos j]
  exact ⟨C,cp,rounded_type_uniform p pos norm d j least⟩

#print axioms rounded_type_uniform
#print axioms rounded_type
end QueryTypes
