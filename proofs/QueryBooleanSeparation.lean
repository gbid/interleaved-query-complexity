import QueryBooleanSequential
import QueryBooleanProgram
namespace QueryDiscount.BooleanGadget
open Finset
open scoped BigOperators
noncomputable def rate : ℝ := 287/500
noncomputable def scale : ℝ := rate/(16/7)
set_option exponentiation.threshold 2048 in
theorem price_ge {n M : ℕ} (hm : 511*n<256*M) : 1≤scale^n*(2:ℝ)^M := by
  have sp : 0<scale := by norm_num [scale,rate]
  have base : (1:ℝ)≤scale^256*2^511 := by norm_num [scale,rate]
  have le : 1≤(scale^n*(2:ℝ)^M)^256 := calc
    _ ≤ (scale^256*(2:ℝ)^511)^n := one_le_pow₀ base
    _ = scale^(256*n)*2^(511*n) := by rw [mul_pow,pow_mul,pow_mul]
    _ ≤ scale^(256*n)*2^(256*M) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hm.le) (by positivity)
    _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm n,Nat.mul_comm M]
  by_contra! h
  exact le.not_gt (pow_lt_one₀ (by positivity) h (by decide))
theorem safe_price {n M : ℕ} (hm : n<M) : 1≤(1/2:ℝ)^n*2^M := by
  have h := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) hm.le
  rw [div_pow,one_pow,one_div,←div_eq_inv_mul];exact (one_le_div (by positivity)).mpr h

theorem interleaving_upper (n : ℕ) : 1-bestSuccess model (7/3) n≤2*rate^n := by
  classical
  let N := copies model (Fin n)
  let b := ⌊(7/3:ℝ)*n⌋₊
  let T := (scan n).cut (fun _ => false) b
  let prob (x : Fin n→Input) := ∏ i,μ (x i)
  let score (c : ℝ) (k : Input→ℕ) (x : Fin n→Input) := c^n*∏i,(μ (x i)*(2:ℝ)^k (x i))
  have norm : (∑x,prob x)=1 := by dsimp [prob];rw [←Fintype.prod_sum];simp [mu_total]
  have pos (x : Fin n→Input) : 0≤prob x := prod_nonneg (fun _ _ => (mu_pos _).le)
  have score_eq (c : ℝ) k x : score c k x=prob x*(c^n*2^(∑i,k (x i))) := by
    dsimp [score,prob];rw [prod_mul_distrib,prod_pow_eq_pow_sum];ring
  have score_sum (c : ℝ) k : (∑x,score c k x)=(c*∑y,μ y*2^(k y))^n := by
    dsimp [score];rw [←mul_sum,←Fintype.prod_sum (fun _ : Fin n => fun y : Input => μ y*2^(k y))]
    simp [mul_pow]
  let bumps := fun x => 128*even x
  have sp : 0<scale := by norm_num [scale,rate]
  have tilt (x : Fin n→Input) : prob x≤accepted N T x+score (1/2) bumps x+score scale marks x := by
    have q := pos x
    have q1 : 0≤score (1/2) bumps x := by rw [score_eq];positivity
    have q2 : 0≤score scale marks x := by rw [score_eq];positivity
    have acc : 0≤accepted N T x := by unfold accepted;split;exact N.nonneg _;exact le_rfl
    by_cases fit : (scan n).depth N.test x≤b
    · have eq := cut_output N.test (fun _ => false) b (scan n) x fit
      rw [(scan_ok n x).1] at eq
      have valid : N.valid x (T.output N.test x)=true := by
        rw [show T.output N.test x=_ from eq];simp [N,copies,model]
      rw [accepted,if_pos valid];change prob x≤prob x+_+_;linarith
    · have slow : (7/3:ℝ)*n<((scan n).depth N.test x:ℝ) := lt_of_not_ge (fun le => fit (Nat.le_floor le))
      rcases slow_marks n x slow with h|h
      · have d : prob x≤score (1/2) bumps x := by
          rw [score_eq];exact le_mul_of_one_le_right q (safe_price h)
        linarith
      · have d : prob x≤score scale marks x := by
          rw [score_eq];exact le_mul_of_one_le_right q (price_ge h)
        linarith
  have all := sum_le_sum (s:=univ) (fun x _ => tilt x)
  rw [norm,sum_add_distrib,sum_add_distrib,score_sum,score_sum,mark_moment] at all
  change _≤_+((1/2)*(∑x,μ x*(2:ℝ)^(128*even x)))^n+(scale*(16/7))^n at all
  rw [even_moment,show scale*(16/7)=rate by norm_num [scale,rate]] at all
  have first : ((1/2)*(ε*2^128+(1-ε)))^n≤rate^n := pow_le_pow_left₀ (by norm_num [ε,evenNum,den,big]) (by norm_num [ε,evenNum,den,big,rate]) _
  have cap (x) : (T.depth N.test x:ℝ)≤(7/3:ℝ)*n := (Nat.cast_le.mpr (cut_depth _ _ _ _ _)).trans (Nat.floor_le (by positivity))
  have mem : (∑ x,accepted N T x) ∈ achievable model (7/3) n := by
    refine ⟨T, cap,?_⟩;simp [successMass,blocks,N]
  have upper := le_csSup (upper_one model mu_total _ _) mem
  dsimp [bestSuccess];linarith
#print axioms interleaving_upper
open Filter Adaptive
theorem randomized_gap :
    ∀ᶠ n in atTop, ∀ {I : Type} [Fintype I] (w : I→ℝ) (P : I→Plan Input Policy n),
      (∀i,0≤w i) → (∑i,w i)=1 →
      (∀i z,Adaptive.payoff (fun (T : Policy) x => (T.depth test x:ℝ)) (P i) z≤(7/3:ℝ)*n) →
      (1001/1000:ℝ)^n*(1-bestSuccess model (7/3) n)≤∑i,w i*failure μ wrong (P i) := by
  obtain ⟨η,ρ,σ,ep,rp,rs,sp,ss,h⟩ := sequential_physical
  let a := (1001/1000:ℝ)*rate/(23/40)
  have ap : 0≤a := by norm_num [a,rate]
  have asmall : a<1 := by norm_num [a,rate]
  have tail := (tendsto_pow_atTop_nhds_zero_of_lt_one ap asmall).eventually_lt_const (show 0<η/4 by linarith)
  have rt := (tendsto_pow_atTop_nhds_zero_of_lt_one rp rs).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  have st := (tendsto_pow_atTop_nhds_zero_of_lt_one sp ss).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  filter_upwards [tail,rt,st] with n small hr hs
  intro I _ w P wp wn bd
  have lw := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (h n (P i) (bd i)) (wp i))
  rw [←sum_mul,wn,one_mul] at lw
  have k : 2*a^n≤η*(1-ρ^n-σ^n) := by nlinarith [mul_nonneg ep.le (show 0≤1/2-ρ^n-σ^n by linarith)]
  have comp := mul_le_mul_of_nonneg_right k (by positivity : 0≤(23/40:ℝ)^n)
  have eq : 2*a^n*(23/40)^n=(1001/1000:ℝ)^n*(2*rate^n) := by
    rw [mul_assoc,←mul_pow,show a*(23/40)=(1001/1000:ℝ)*rate by dsimp [a];ring,mul_pow];ring
  rw [eq] at comp
  exact (mul_le_mul_of_nonneg_left (interleaving_upper n) (by positivity)).trans (comp.trans lw)
#print axioms randomized_gap
end QueryDiscount.BooleanGadget
