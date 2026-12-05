import QueryPairLottery
namespace QueryDiscount.PairCertificate
open scoped BigOperators
noncomputable section

/-- On every sufficiently large paired instance the lower bound is an actual
positive multiple of the exponential. The cap allows the extra singleton query
budget used when projecting an odd-size solver onto its first 2m letters. -/
theorem eventual_hard_word :
    ∃N:ℕ,∀m≥N,∀b:ℕ, (b:ℝ)≤(9931/5000)*(2*m+1) →
    ∀A : Lottery (Fin m×Ask) (Fin m→Out),
      (∀i∈A.coins,∀x,(A.policy i).depth (copies model (Fin m)).test x≤b) →
      ∃x : Fin m→Atom,
        (319/80000:ℝ)*Real.exp (-(9761/100000)*m)≤A.mean (fun T => wrong T x) := by
  obtain ⟨a,ap,l,lp,H⟩ := hard_word
  obtain ⟨N,hN⟩ := exists_nat_ge (max (200000:ℝ) (max (300000/a) (3000000/l)))
  refine ⟨N,?_⟩
  intro m hm b budget A cap
  have large := hN.trans (show (N:ℝ)≤m by exact_mod_cast hm)
  have fine : (200000:ℝ)≤m := (le_max_left ..).trans large
  obtain ⟨x,hx⟩ := H m b (by linarith) A cap
  have bound (y : ℝ) (hy : 3≤y) : Real.exp (-y)≤1/4 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<4)]
    linarith [Real.add_one_le_exp y]
  have ha := (div_le_iff₀ ap).mp ((le_max_left ..).trans ((le_max_right ..).trans large) : 300000/a≤m)
  have hl := (div_le_iff₀ lp).mp ((le_max_right ..).trans ((le_max_right ..).trans large) : 3000000/l≤m)
  have ea := bound (a*(m/100000)) (by linarith)
  have el := bound (l*(m/1000000)) (by linarith)
  rw [←neg_mul] at ea el
  refine ⟨x,le_trans ?_ hx⟩
  have pos := Real.exp_pos (-(9761/100000:ℝ)*m)
  nlinarith [mul_le_mul_of_nonneg_left (add_le_add ea el) pos.le]
#print axioms eventual_hard_word
end
end QueryDiscount.PairCertificate
