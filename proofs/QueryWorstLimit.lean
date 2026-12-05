import QueryGame
import QueryRandomUpper

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type}
def successAt (M : Model X Q Z) (x : X) (T : Tree Q Z) : ℝ := if M.valid x (T.output M.test x) then 1 else 0

def feasibleRandom (M : Model X Q Z) (ε : ℝ) (n : ℕ) : Set ℕ :=
  {k | ∃ A : Lottery (Fin n × Q) (Fin n → Z),
    (∀ r ∈ A.coins,∀ x,(A.policy r).depth (copies M (Fin n)).test x ≤ k) ∧
    ∀ x,1-ε ≤ A.mean (successAt (copies M (Fin n)) x)}

theorem lottery_average (M : Model X Q Z) (U : Finset X) (A : Lottery Q Z) :
    A.mean (successMass M U) = ∑ x ∈ U,M.mass x * A.mean (successAt M x) := by
  unfold Lottery.mean successMass
  simp_rw [mul_sum];rw [sum_comm]
  apply sum_congr rfl;intro x _;apply sum_congr rfl;intro r _
  unfold accepted successAt;split <;> ring

variable [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

theorem randomized_depth_limit (M : Model X Q Z) (soluble : ∃ T,globalExact M T) {ε : ℝ}
    (ep : 0 < ε) (el : ε < 1) :
    Tendsto (fun n : ℕ => (sInf (feasibleRandom M ε n) : ℕ)/(n:ℝ)) atTop (𝓝 (sInf (lasVegasBudgets M))) := by
  classical
  obtain ⟨L,A,v,lp,eq,ag,ub,vp,vn,lb⟩ := optimal_game M soluble
  rw [←eq];apply depth_limit_of_rates
  · intro t ht
    obtain ⟨w,wp,wn,h⟩ := near_hard M vp vn ht lb
    let N := reweight M w wp
    obtain ⟨ρ,p,s,le⟩ := strong_converse N univ wn t h
    have ev := (tendsto_pow_atTop_nhds_zero_of_lt_one p s).eventually_lt_const (show 0<1-ε by linarith)
    filter_upwards [ev] with n he
    intro k hk;obtain ⟨D,bd,succ⟩ := hk
    by_contra! less
    let S := blocks (univ:Finset X) n
    have cap (r : D.Coin) (hr : r∈D.coins) : successMass (copies N (Fin n)) S (D.policy r) ≤ ρ^n := by
      rw [capped (copies N (Fin n)) S (D.policy r) (t*n) (fun x _ => (Nat.cast_le.mpr (bd r hr x)).trans less)]
      exact le n (D.policy r)
    have top := (D.mono _ _ cap).trans_eq (D.mean_const (ρ^n))
    have norm : ∑ x ∈ S,(copies N (Fin n)).mass x = 1 := by
      change ∑ x ∈ Fintype.piFinset (fun _ : Fin n => (univ : Finset X)),∏ i,w (x i) = 1
      rw [←prod_univ_sum];simp [wn]
    have bot : 1-ε ≤ D.mean (successMass (copies N (Fin n)) S) := by
      rw [lottery_average]
      calc
        1-ε = (∑ x ∈ S,(copies N (Fin n)).mass x)*(1-ε) := by rw [norm,one_mul]
        _ ≤ _ := by
          rw [sum_mul];apply sum_le_sum;intro x _
          exact mul_le_mul_of_nonneg_left (succ x) ((copies N (Fin n)).nonneg x)
    linarith
  · intro t ht
    have corr : ∀ x ∈ (univ:Finset X),∀ r ∈ A.coins,0<A.prob r → M.valid x ((A.policy r).output M.test x) = true :=
      fun x _ r hr _ => ag r hr x
    obtain ⟨ρ,p,s,build⟩ := randomized_achieve M univ univ_nonempty A.coins A.prob A.nonneg A.normalized
      A.policy corr (Classical.choice ‹Nonempty Z›) (lp.trans ht.le) (fun x _ => (ub x).trans_lt ht)
    have ev := (tendsto_pow_atTop_nhds_zero_of_lt_one p s).eventually_lt_const ep
    filter_upwards [ev] with n he
    obtain ⟨trees,bd,succ⟩ := build n
    let D : Lottery (Fin n × Q) (Fin n → Z) := {
      Coin := Fin n → A.Coin,coins := blocks A.coins n,prob := fun r => ∏ i,A.prob (r i),
      nonneg := fun r => prod_nonneg (fun _ _ => A.nonneg _),
      normalized := by
        change ∑ r ∈ Fintype.piFinset (fun _ : Fin n => A.coins),∏ i,A.prob (r i) = 1
        rw [←prod_univ_sum];simp [A.normalized]
      policy := trees }
    refine ⟨⌊t*n⌋₊,⟨D,fun r _ x => Nat.le_floor (bd r x),?_⟩,Nat.floor_le (mul_nonneg (lp.trans ht.le) (Nat.cast_nonneg _))⟩
    intro x
    have h := succ x (Fintype.mem_piFinset.mpr (fun _ => mem_univ _))
    apply (show 1-ε ≤ 1-ρ^n by linarith).trans (h.trans_eq ?_)
    apply sum_congr rfl;intro r _
    simp [D,successAt,mul_ite]

#print axioms randomized_depth_limit
end QueryDiscount
