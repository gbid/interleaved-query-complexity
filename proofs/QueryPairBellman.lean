import QueryPairKnown
namespace QueryDiscount.PairCertificate
open Finset
open scoped BigOperators
noncomputable section

def badWork (a δ W : ℝ) (b : ℕ) := Real.exp (-a*(W-(1+δ)*b))
def badLike (l δ K L : ℝ) (b : ℕ) := Real.exp (-l*(L-K-δ*b))
def lower (a l δ W K L : ℝ) (b : ℕ) :=
  Real.exp (-L)*(1-badWork a δ W b-badLike l δ K L b)

theorem stopped (a l δ W K L : ℝ) (b : ℕ) (lp : 0≤l) (dp : 0≤δ) (kp : 0≤K) :
    lower a l δ W K L b≤1 := by
  by_cases h : 0≤L
  · have gain : Real.exp (-L)≤1 := Real.exp_le_one_iff.mpr (by linarith)
    apply le_trans _ gain
    unfold lower;apply mul_le_of_le_one_right (Real.exp_nonneg _)
    unfold badWork badLike;linarith [Real.exp_nonneg (-a*(W-(1+δ)*b)),Real.exp_nonneg (-l*(L-K-δ*b))]
  · have bad : 1≤badLike l δ K L b := by
      apply Real.one_le_exp
      nlinarith [mul_nonneg dp (Nat.cast_nonneg b),mul_nonneg lp
        (show 0≤K+δ*b-L by nlinarith [mul_nonneg dp (Nat.cast_nonneg b)])]
    unfold lower
    apply (mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) _).trans zero_le_one
    have nn : 0≤badWork a δ W b := Real.exp_nonneg _
    linarith
theorem settled_lower (a l δ K L : ℝ) (b : ℕ) (ap : 0≤a) (dp : 0≤δ) :
    lower a l δ 0 K L b≤0 := by
  have work : 1≤badWork a δ 0 b := by
    apply Real.one_le_exp;simpa using mul_nonneg ap (mul_nonneg (by linarith : 0≤1+δ) (Nat.cast_nonneg b))
  unfold lower
  apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
  have nn : 0≤badLike l δ K L b := Real.exp_nonneg _
  linarith

/-- Binary or general finite outcomes, including zero-probability branches.
The nominal probability of tilted overflow is bounded below at every budget
and every likelihood threshold by a single Bellman subsolution. -/
theorem one_step {Y : Type} [Fintype Y] (p q inc w k : Y→ℝ)
    (a l δ W K L : ℝ) (b : ℕ)
    (total : ∑y,q y=1) (change : ∀y,p y*Real.exp (inc y)=q y)
    (work : (∑y,q y*Real.exp (-a*(w y-W+1+δ)))≤1)
    (ent : (∑y,q y*Real.exp (l*(inc y+k y-K-δ)))≤1) :
    lower a l δ W K L (b+1)≤
      ∑y,p y*lower a l δ (w y) (k y) (L-inc y) b := by
  classical
  have workRow (y) : badWork a δ (w y) b=
      badWork a δ W (b+1)*Real.exp (-a*(w y-W+1+δ)) := by
    unfold badWork;rw [←Real.exp_add];congr 1;push_cast;ring
  have entRow (y) : badLike l δ (k y) (L-inc y) b=
      badLike l δ K L (b+1)*Real.exp (l*(inc y+k y-K-δ)) := by
    unfold badLike;rw [←Real.exp_add];congr 1;push_cast;ring
  have localChange (y) : p y*Real.exp (-(L-inc y))=Real.exp (-L)*q y := by
    rw [show -(L-inc y)=-L+inc y by ring,Real.exp_add,←change y];ring
  have identity : (∑y,p y*lower a l δ (w y) (k y) (L-inc y) b) =
      Real.exp (-L)*(1-badWork a δ W (b+1)*(∑y,q y*Real.exp (-a*(w y-W+1+δ)))-
         badLike l δ K L (b+1)*(∑y,q y*Real.exp (l*(inc y+k y-K-δ)))) := by
    unfold lower
    simp_rw [←mul_assoc,localChange,workRow,entRow]
    rw [←sum_congr rfl (fun y (_ : y∈univ) =>
      show Real.exp (-L)*(q y*(1-badWork a δ W (b+1)*Real.exp (-a*(w y-W+1+δ))-
        badLike l δ K L (b+1)*Real.exp (l*(inc y+k y-K-δ))))=
        Real.exp (-L)*q y*(1-badWork a δ W (b+1)*Real.exp (-a*(w y-W+1+δ))-
        badLike l δ K L (b+1)*Real.exp (l*(inc y+k y-K-δ))) by ring)]
    rw [←mul_sum]
    congr 1
    simp_rw [mul_sub,mul_one,mul_left_comm (q _) (badWork _ _ _ _),
      mul_left_comm (q _) (badLike _ _ _ _ _)]
    rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,←mul_sum,total]
  rw [identity];unfold lower
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  have hc := mul_le_mul_of_nonneg_left work (Real.exp_nonneg (-a*(W-(1+δ)*(b+1:ℕ))))
  have he := mul_le_mul_of_nonneg_left ent (Real.exp_nonneg (-l*(L-K-δ*(b+1:ℕ))))
  change badWork a δ W (b+1)*_≤badWork a δ W (b+1)*1 at hc
  change badLike l δ K L (b+1)*_≤badLike l δ K L (b+1)*1 at he
  linarith

#print axioms one_step
end
end QueryDiscount.PairCertificate
