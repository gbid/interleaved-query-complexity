import QueryTaggedLastFair
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
namespace QueryDiscount.Missing
open Finset Filter Cert
open scoped BigOperators Topology
noncomputable def oracle (n : ℕ) := sSup (Set.range (fun p : Law X => bayes p n))
theorem oracle_at {n} {s : ℝ} (sn : 0≤s) (ss : s≤1) (maxi : ∀u,0≤u → u≤1 → envelope u n≤envelope s n) :
    oracle n=envelope s n := by
  let S := Set.range (fun p : Law X => bayes p n)
  have bd (p : Law X) : bayes p n≤envelope s n := by
    have sn (t) : 0≤tagMass p t := sum_nonneg (fun d _ => p.nn (t,d))
    apply (iid_upper p n).trans;apply maxi _ (sn _);linarith [sn false,tag_sum p]
  have yes : envelope s n∈S := ⟨balanced s sn ss,fair_exact sn ss n⟩
  exact le_antisymm (csSup_le ⟨_,yes⟩ (by rintro _ ⟨p,rfl⟩;exact bd p))
    (le_csSup (show BddAbove S from ⟨_,by rintro _ ⟨p,rfl⟩;exact bd p⟩) yes)
theorem two : oracle 1=2/9 := by
  have max : ∀u : ℝ,0≤u → u≤1 → envelope u 1≤envelope (1/3) 1 := by
    intro u a b;norm_num [envelope]
    by_cases v : u≤1/3
    · right;nlinarith [mul_nonneg (sub_nonneg.mpr v) (show 0≤2/3-u by linarith)]
    · left;nlinarith [mul_nonneg (show 0≤u-1/3 by linarith) (show 0≤5/3-u by linarith)]
  rw [oracle_at (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1:ℝ)/3≤1) max];norm_num [envelope]
theorem one : oracle 0=1/3 := by
  have max : ∀u : ℝ,0≤u → u≤1 → envelope u 0≤envelope (1/3) 0 := by
    intro u a b;norm_num [envelope];by_cases v : u≤1/3
    · right;assumption
    · left;linarith
  rw [oracle_at (by norm_num : (0:ℝ)≤1/3) (by norm_num : (1:ℝ)/3≤1) max];norm_num [envelope]
noncomputable def opt (n : ℕ) : ℝ := 1/(n+1)
theorem amgm {n : ℕ} (np : 0<n) {s : ℝ} (sn : 0≤s) (ss : s≤1) :
    s*(1-s)^n≤opt n*(1-opt n)^n := by
  have pos := Nat.cast_pos (α:=ℝ).mpr np
  let z : Fin (n+1)→ℝ := Fin.cons s (fun _ => (1-s)/n)
  have non i : 0≤z i := Fin.cases sn (fun _ => div_nonneg (sub_nonneg.mpr ss) pos.le) i
  have prod : ∏i,z i=s*((1-s)/n)^n := by rw [Fin.prod_univ_succ];simp [z,div_pow]
  have sum : ∑i,z i=1 := by rw [Fin.sum_univ_succ];simp [z,pos.ne'];field_simp;ring
  have h := Real.geom_mean_le_arith_mean (univ : Finset (Fin (n+1))) (fun _ => 1) z (fun _ _ => zero_le_one) (by simp;positivity) (fun i _ => non i)
  simp only [Real.rpow_one,one_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,prod,sum] at h
  have base : 0≤s*((1-s)/(n:ℝ))^n := mul_nonneg sn (pow_nonneg (div_nonneg (sub_nonneg.mpr ss) pos.le) _)
  have raised := pow_le_pow_left₀ (Real.rpow_nonneg base _) h (n+1)
  rw [Real.rpow_inv_natCast_pow base (Nat.succ_ne_zero _)] at raised
  have num : (1-opt n)=(n:ℝ)/(n+1) := by unfold opt;field_simp;ring
  rw [num,opt,div_pow];rw [div_pow,pow_succ] at raised
  push_cast at raised
  have den : 0<(n:ℝ)^n := pow_pos pos _
  calc
    s*(1-s)^n = (s*((1-s)^n/(n:ℝ)^n))*(n:ℝ)^n := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right raised den.le
    _ = _ := by rw [div_pow];field_simp;simp
theorem many (n : ℕ) (large : 2≤n) : oracle n=opt n*(1-opt n)^n := by
  have np := Nat.cast_nonneg (α:=ℝ) n
  have lo : 0<opt n := by unfold opt;positivity
  have hi : opt n≤1/3 := by unfold opt;apply one_div_le_one_div_of_le (by norm_num);exact_mod_cast (show 3≤n+1 by omega)
  have ss : opt n≤1 := by linarith
  have eq : envelope (opt n) n=opt n*(1-opt n)^n := by
    apply min_eq_right;rw [pow_succ];nlinarith [mul_nonneg (pow_nonneg (sub_nonneg.mpr ss) n) (show 0≤1-3*opt n by linarith)]
  rw [oracle_at lo.le ss (fun s a b => (min_le_right _ _).trans ((amgm (by omega : 0<n) a b).trans_eq eq.symm)),eq]
theorem ratio_formula {n : ℕ} (large : 2≤n) :
    Cert.err (copies model (Fin (n+1))) (2*n+1)/oracle n=((n:ℝ)+1)/(n+3)*(1+1/n)^n := by
  have pos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have base : (1-opt n)⁻¹=1+1/(n:ℝ) := by unfold opt;field_simp [pos.ne'];ring
  rw [worst,many _ large,div_eq_mul_inv,mul_inv,←inv_pow,base,opt];field_simp
theorem ratio_limit : Tendsto (fun n : ℕ => Cert.err (copies model (Fin (n+1))) (2*n+1)/oracle n)
    atTop (𝓝 (Real.exp 1)) := by
  have g : Tendsto (fun n : ℕ => 2/((n:ℝ)+3)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop _ tendsto_natCast_atTop_atTop)
  have pre : Tendsto (fun n : ℕ => ((n:ℝ)+1)/(n+3)) atTop (𝓝 1) := by
    have eq (n:ℕ) : ((n:ℝ)+1)/(n+3)=1-2/(n+3) := by field_simp;ring
    simpa [eq] using (tendsto_const_nhds (x:=(1:ℝ))).sub g
  apply Tendsto.congr' _ (by simpa only [one_mul] using pre.mul (Real.tendsto_one_add_div_pow_exp 1))
  filter_upwards [eventually_ge_atTop 2] with n hn;exact (ratio_formula hn).symm

theorem strict (n : ℕ) (np : 0<n) : oracle n<Cert.err (copies model (Fin (n+1))) (2*n+1) := by
  by_cases first : n=1
  · subst n;rw [worst,two];norm_num
  have large : 2≤n := by omega
  have pos : 0<(n:ℝ) := Nat.cast_pos.mpr np
  have nn : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have bound := one_add_mul_le_pow (a:=(1:ℝ)/n) (by linarith [one_div_pos.mpr pos] : -(2:ℝ)≤1/n) n
  have twice : (2:ℝ)≤(1+1/(n:ℝ))^n := by norm_num [one_div,pos.ne'] at bound ⊢;exact bound
  have high : 1<((n:ℝ)+1)/(n+3)*2 := by rw [div_mul_eq_mul_div,lt_div_iff₀ (by positivity)];linarith
  have ratio := high.trans_le (mul_le_mul_of_nonneg_left twice (by positivity))
  rw [←ratio_formula large] at ratio
  have op : 0<oracle n := by
    rw [many _ large];apply mul_pos (by unfold opt;positivity)
    apply pow_pos;unfold opt;apply sub_pos.mpr;apply (div_lt_one (by positivity)).mpr;linarith
  simpa only [one_mul] using (lt_div_iff₀ op).mp ratio
#print axioms strict

#print axioms two
#print axioms many
#print axioms ratio_limit
end QueryDiscount.Missing
