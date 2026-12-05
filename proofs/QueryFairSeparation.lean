import QueryFairSequential
import QueryFairProgram
namespace QueryDiscount.Fair
open Finset
open scoped BigOperators
def decode (w : Q→Bool) : X := ⟨(∑q,2^q.val*(w q).toNat)%32,Nat.mod_lt _ (by decide)⟩
theorem written : ∀x,decode (fun q => test q x)=x := by decide
theorem read : ∀(w : Q→Bool) q,test q (decode w)=w q := by decide
def bitEquiv : X ≃ (Q→Bool) := ⟨fun x q => test q x,decode,written,fun w => funext (read w)⟩
theorem fair_atom (n : ℕ) (x : Fin n→X) : (copies model (Fin n)).mass x=(1/2:ℝ)^(5*n) := by
  simp [copies,model,μ,pow_mul];norm_num
open Filter Adaptive
theorem randomized_gap :
    ∀ᶠ n in atTop, ∀ {I : Type} [Fintype I] (w : I→ℝ) (P : I→Plan X Policy n),
      (∀i,0≤w i) → (∑i,w i)=1 →
      (∀i z,Adaptive.payoff (fun (T : Policy) x => (T.depth test x:ℝ)) (P i) z≤(35/9:ℝ)*n) →
      (101/100:ℝ)^n*(1-bestSuccess model (35/9) n)≤∑i,w i*failure μ wrong (P i) := by
  obtain ⟨ρ,σ,rp,rs,sp,ss,h⟩ := sequential_physical
  let η := (1/32:ℝ)
  have ep : 0<η := by norm_num [η]
  let rate := (9/16:ℝ)
  let a : ℝ := (101/100:ℝ)*rate/(57/100)
  have ap : 0≤a := by norm_num [a,rate]
  have asmall : a<1 := by norm_num [a,rate]
  have tail := (tendsto_pow_atTop_nhds_zero_of_lt_one ap asmall).eventually_lt_const (show 0<η/4 by linarith)
  have rt := (tendsto_pow_atTop_nhds_zero_of_lt_one rp rs).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  have st := (tendsto_pow_atTop_nhds_zero_of_lt_one sp ss).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  filter_upwards [tail,rt,st] with n small hr hs
  intro I _ w P wp wn bd
  have lw := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (h n (P i) (bd i)) (wp i))
  rw [←sum_mul,wn,one_mul] at lw
  have k : 2*a^n≤η*(1-ρ^n-σ^n) := by dsimp [η] at small ⊢;linarith
  have comp := mul_le_mul_of_nonneg_right k (by positivity : 0≤(57/100:ℝ)^n)
  have eq : 2*a^n*(57/100)^n=(101/100:ℝ)^n*(2*rate^n) := by
    rw [mul_assoc,←mul_pow,show a*(57/100)=(101/100:ℝ)*rate by dsimp [a];ring,mul_pow];ring
  rw [eq] at comp
  have upper : 1-bestSuccess model (35/9) n≤2*rate^n := by
    have p : 0≤rate^n := by dsimp [rate];positivity
    exact (interleaving_upper n).trans (by change rate^n≤2*rate^n;linarith)
  exact (mul_le_mul_of_nonneg_left upper (by positivity)).trans (comp.trans lw)
#print axioms randomized_gap
open MeasureTheory
theorem private_tapes :
    ∀ᶠ n in atTop,∀ {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω) [IsProbabilityMeasure m]
      (P : Ω→Plan X Policy n), (∀ω z,Adaptive.payoff (fun (T : Policy) x => (T.depth test x:ℝ)) (P ω) z≤(35/9:ℝ)*n) →
      Integrable (fun ω => failure μ wrong (P ω)) m →
      (101/100:ℝ)^n*(1-bestSuccess model (35/9) n)≤∫ω,failure μ wrong (P ω) ∂m := by
  filter_upwards [randomized_gap] with n hn
  intro Ω _ m _ P bd ig
  have det (ω : Ω) : (101/100:ℝ)^n*(1-bestSuccess model (35/9) n)≤failure μ wrong (P ω) := by
    simpa using hn (I:=Unit) (fun _ => 1) (fun _ => P ω) (fun _ => zero_le_one) (by simp) (fun _ => bd ω)
  simpa using integral_mono (integrable_const _) ig det
#print axioms private_tapes
end QueryDiscount.Fair
