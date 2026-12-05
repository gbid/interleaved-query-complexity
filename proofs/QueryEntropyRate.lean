import QueryEntropyPhysical
namespace QueryDiscount.EntropyRate
open Finset Cert EntropyPhysical PairCertificate
open scoped BigOperators
variable {X Q Z R : Type} [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z] [Fintype R]

theorem eventual (M : Model X Q Z) (C : Certificate M R) (r : R) (root : C.cell r=univ)
    (norm : ∑x,M.mass x=1) (π : ℝ) (pp : 0≤π) (floor : ∀x,π≤M.mass x)
    {t κ : ℝ} (tp : 0≤t) (work : t<C.W r) (ent : C.K r<κ) :
    ∃N : ℕ,∀n≥N,∀b : ℕ,(b:ℝ)≤t*n → ∀T : Tree (Fin n×Q) (Fin n→Z),
      (∀x,T.depth (copies M (Fin n)).test x≤b) →
      (π/2)*Real.exp (-κ*n)≤1-successMass (copies M (Fin n)) (blocks univ n) T := by
  classical
  let gap := min (C.W r-t) (κ-C.K r)
  have gp : 0<gap := lt_min (sub_pos.mpr work) (sub_pos.mpr ent)
  let δ := gap/(2*(t+1))
  have den : (0:ℝ)<2*(t+1) := by linarith
  have dp : 0<δ := div_pos gp den
  have formula : δ*(2*(t+1))=gap := div_mul_cancel₀ _ den.ne'
  have wd : gap≤C.W r-t := min_le_left .. 
  have kd : gap≤κ-C.K r := min_le_right ..
  have w : 0<C.W r-(1+δ)*t := by nlinarith
  have k : 0<κ-C.K r-δ*t := by nlinarith
  -- Use one copy of the one-row price selection for every number of rows.
  obtain ⟨a,ap,l,lp,prices⟩ := EntropyPhysical.prices M C δ dp
  let w0 := C.W r-(1+δ)*t
  let k0 := κ-C.K r-δ*t
  obtain ⟨N,hn⟩ := exists_nat_ge (max (3/(a*w0)) (3/(l*k0)))
  refine ⟨N,fun n yn b budget T cap => ?_⟩
  have large := hn.trans (show (N:ℝ)≤n by exact_mod_cast yn)
  have ea : 3≤(a*w0)*n := by have v := (div_le_iff₀ (mul_pos ap w)).mp ((le_max_left ..).trans large);linarith
  have el : 3≤(l*k0)*n := by have v := (div_le_iff₀ (mul_pos lp k)).mp ((le_max_right ..).trans large);linarith
  let S : Cert.Box X (Fin n) := fun _ => univ
  let g : Fin n→R := fun _ => r
  have eqBox : C.cell ∘ g=S := by funext i;exact root
  have fact := EntropyPhysical.at_prices (I:=Fin n) M C δ dp a ap l lp prices b g (κ*n)
  rw [eqBox,show Cert.mass M S=1 by simp [S,Cert.mass,Cert.localMass,norm],one_mul] at fact
  simp only [g,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at fact
  have decay {y : ℝ} (h : 3≤y) : Real.exp (-y)≤1/4 := by
    rw [Real.exp_neg,inv_eq_one_div,div_le_div_iff₀ (Real.exp_pos _) (by norm_num : (0:ℝ)<4)]
    linarith [Real.add_one_le_exp y]
  have workGap : w0*n ≤ n*C.W r-(1+δ)*b := by
    dsimp [w0];nlinarith [mul_le_mul_of_nonneg_left budget (show 0≤1+δ by linarith)]
  have entGap : k0*n ≤ κ*n-n*C.K r-δ*b := by
    dsimp [k0];nlinarith [mul_le_mul_of_nonneg_left budget dp.le]
  have gap1 : badWork a δ (n*C.W r) b ≤ 1/4 := by
    unfold badWork
    rw [neg_mul]
    apply decay
    nlinarith [mul_le_mul_of_nonneg_left workGap ap.le]
  have gap2 : badLike l δ (n*C.K r) (κ*n) b ≤1/4 := by
    unfold badLike
    rw [neg_mul]
    apply decay
    nlinarith [mul_le_mul_of_nonneg_left entGap lp.le]
  have lo : Real.exp (-κ*n)/2 ≤ Cert.value M b S := by
    apply le_trans _ fact
    unfold lower
    rw [neg_mul]
    nlinarith [mul_nonneg (Real.exp_nonneg (-(κ*n))) (show 0≤1/2-badWork a δ (n*C.W r) b-badLike l δ (n*C.K r) (κ*n) b by linarith)]
  have final := Cert.physical_bound M pp floor norm T b S (fun x _ => cap x)
  rw [Cert.root_loss M norm T] at final
  apply le_trans _ final
  nlinarith [mul_le_mul_of_nonneg_left lo pp]

#print axioms eventual
end QueryDiscount.EntropyRate
