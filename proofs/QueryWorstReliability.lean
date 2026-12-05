import QueryReliabilityBlock
import QueryReliabilityThreshold
namespace QueryDiscount.Cert
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
noncomputable def worstRate (M : Model X Q Z) (t : ℝ) :=
  sInf ((fun n : ℕ => -Real.log (Ew M t n)/n) '' Set.Ici 1)
theorem block_above (M : Model X Q Z) {t : ℝ} (tp : 0≤t) {r : ℕ} (rp : 0<r)
    (er : 0<Ew M t r) {L : ℝ} (large : -Real.log (Ew M t r)/r<L) :
    ∀ᶠ n : ℕ in atTop,-Real.log (Ew M t n)/n<L := by
  let a := -Real.log (Ew M t r)/(r:ℝ)
  let c := (a+L)/2
  have rr := Nat.cast_pos (α:=ℝ).mpr rp
  have az : 0≤a := div_nonneg (neg_nonneg.mpr (Real.log_nonpos er.le (err_bounds _ _).2)) rr.le
  have ac : a<c := by dsimp [c];change a<L at large;linarith
  have cl : c<L := by dsimp [c];change a<L at large;linarith
  have cp := az.trans_lt ac
  let d := Real.exp (-c*r)
  have dp : 0<d := Real.exp_pos _
  have small : d<Ew M t r := by
    rw [←Real.exp_log er];apply Real.exp_lt_exp.mpr
    have le := (div_lt_iff₀ rr).mp ac;linarith
  obtain ⟨m,mp,h⟩ := block_lower M tp r rp dp small
  have negligible := (tendsto_const_div_atTop_nhds_zero_nat (-Real.log m)).eventually_lt_const (show 0<L-c by linarith)
  filter_upwards [h,negligible,eventually_gt_atTop 0] with n cert van np
  have log := Real.log_le_log (mul_pos mp (pow_pos dp _)) cert
  rw [Real.log_mul mp.ne' (pow_pos dp _).ne',Real.log_pow,show Real.log d=-c*r from Real.log_exp _] at log
  have nr := Nat.cast_pos (α:=ℝ).mpr np
  have qr : ((n/r:ℕ):ℝ)*r≤n := by exact_mod_cast Nat.div_mul_le_self n r
  have mult := mul_le_mul_of_nonneg_left qr cp.le
  have le := (div_lt_iff₀ nr).mp van
  apply (div_lt_iff₀ nr).mpr;nlinarith

theorem worst_failure_limit (M : Model X Q Z) {t : ℝ} (tp : 0≤t) (one : 0<Ew M t 1) :
    Tendsto (fun n : ℕ => -Real.log (Ew M t n)/n) atTop (𝓝 (worstRate M t)) := by
  let f (n : ℕ) := -Real.log (Ew M t n)/n
  have nz : 0<curve (flat M) t 1 := by
    by_contra! h
    have eq := le_antisymm h (c_bounds _ (flat_norm M) 1 _).1
    exact one.ne' ((flat_link M 1 _).2 eq)
  have pos (n : ℕ) (np : 0<n) : 0<Ew M t n :=
    (mul_pos (by positivity : 0<(Fintype.card X:ℝ)⁻¹) (positive _ tp nz n np)).trans_le (flat_link M n _).1
  have nn (n : ℕ) : 0≤f n :=
    div_nonneg (neg_nonneg.mpr (Real.log_nonpos (err_bounds _ _).1 (err_bounds _ _).2)) (Nat.cast_nonneg _)
  let D := f '' Set.Ici 1
  have non : D.Nonempty := ⟨f 1,1,by simp,rfl⟩
  have bounded : BddBelow D := ⟨0,fun _ ⟨n,_,e⟩ => e ▸ nn n⟩
  rw [tendsto_order]
  constructor
  · intro l low;filter_upwards [eventually_gt_atTop 0] with n np
    exact low.trans_le (csInf_le bounded ⟨n,np,rfl⟩)
  · intro L high
    obtain ⟨y,⟨r,rp,rfl⟩,lt⟩ := (csInf_lt_iff bounded non).mp high
    exact block_above M tp rp (pos r rp) lt
theorem worst_all_budgets (M : Model X Q Z) {t : ℝ} (tp : 0≤t) :
    (Ew M t 1=0 ∧ ∀n,Ew M t n=0) ∨ (0<Ew M t 1 ∧
      Tendsto (fun n : ℕ => -Real.log (Ew M t n)/n) atTop (𝓝 (worstRate M t))) := by
  have non : 0≤Ew M t 1 := (err_bounds _ _).1
  rcases non.eq_or_lt with z|p
  · have eq : curve (flat M) t 1=0 := by
      have low := (flat_link M 1 ⌊t*(1:ℕ)⌋₊).1
      change (Fintype.card X:ℝ)⁻¹*curve (flat M) t 1≤Ew M t 1 at low
      have ip : 0<(Fintype.card X:ℝ)⁻¹ := by positivity
      have nn := (c_bounds (flat M) (flat_norm M) 1 ⌊t*(1:ℕ)⌋₊).1
      change 0≤curve (flat M) t 1 at nn
      exact le_antisymm (by nlinarith) nn
    exact Or.inl ⟨z.symm,fun n => (flat_link M n _).2 (zero_all _ (flat_norm M) tp eq n)⟩
  · exact Or.inr ⟨p,worst_failure_limit M tp p⟩
#print axioms worst_all_budgets
end QueryDiscount.Cert
