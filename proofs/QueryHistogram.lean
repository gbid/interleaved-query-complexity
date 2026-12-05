import QueryMinimax
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

namespace QueryDiscount.Histogram
open Finset Set
open scoped BigOperators
variable {X J : Type} [Fintype X] [Fintype J] [Nonempty J]

noncomputable def atom (c : X → J → ℝ) (d : X → J → ℝ)
    (u : J → ℝ) (s : ℝ) (x : X) := ∑ j,u j*c x j*Real.exp (s*d x j)

noncomputable def logScore (c d : X → J → ℝ) (u : J → ℝ) (s : ℝ) :=
  ∑ x,Real.log (atom c d u s x)

theorem product_convex (c d : X → J → ℝ) (u : J → ℝ)
    (uc : ∀ x j,0 ≤ u j*c x j) :
    ConvexOn ℝ univ (fun s => ∏ x,atom c d u s x) := by
  classical
  let w (a : X → J) := ∏ x,u (a x)*c x (a x)
  let e (a : X → J) := ∑ x,d x (a x)
  have ex (s : ℝ) : ∏ x,atom c d u s x = ∑ a : X → J,w a * Real.exp (s*e a) := by
    unfold atom;rw [Fintype.prod_sum]
    apply sum_congr rfl;intro a _
    simp [w,e,Finset.prod_mul_distrib,mul_sum,Real.exp_sum]
  refine ⟨convex_univ,?_⟩
  intro l _ r _ a b ha hb hab
  simp only [smul_eq_mul,ex,mul_sum,←sum_add_distrib]
  apply sum_le_sum;intro g _
  have ep := convexOn_exp.2 (x:=l*e g) (y:=r*e g) trivial trivial ha hb hab
  simp only [smul_eq_mul] at ep
  have pos : 0 ≤ w g := prod_nonneg (fun x _ => uc x (g x))
  calc
    _ = w g * Real.exp (a*(l*e g)+b*(r*e g)) := by ring_nf
    _ ≤ w g * (a*Real.exp (l*e g)+b*Real.exp (r*e g)) := mul_le_mul_of_nonneg_left ep pos
    _ = _ := by ring

noncomputable def smooth (δ : ℝ) (p : J → ℝ) (j : J) :=
  (1-δ)*p j + δ / Fintype.card J

theorem fixed_histogram_saddle (c d : X → J → ℝ) (cn : ∀ x j,0≤c x j)
    (live : ∀ x,∃ j,0<c x j) {δ K : ℝ} (pos : 0<δ) (small : δ≤1) (bound : 0≤K) :
    ∃ s ∈ Icc 0 K, ∃ p ∈ stdSimplex ℝ J,
      ∀ r ∈ Icc 0 K, ∀ q ∈ stdSimplex ℝ J,
        logScore c d (smooth δ q) s ≤ logScore c d (smooth δ p) r := by
  classical
  let F (s : ℝ) (p : J → ℝ) := logScore c d (smooth δ p) s
  have sp (p : J → ℝ) (hp : p∈stdSimplex ℝ J) (j : J) : 0<smooth δ p j := by
    have card : (0:ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr small) (hp.1 j)) (div_pos pos card)
  have ap (s : ℝ) (p : J → ℝ) (hp : p∈stdSimplex ℝ J) (x : X) :
      0<atom c d (smooth δ p) s x := by
    obtain ⟨j,hj⟩ := live x
    apply sum_pos'
    · intro j _;exact mul_nonneg (mul_nonneg (sp p hp j).le (cn x j)) (Real.exp_nonneg _)
    · exact ⟨j,mem_univ _,mul_pos (mul_pos (sp p hp j) hj) (Real.exp_pos _)⟩
  have sc (p : J → ℝ) (hp : p∈stdSimplex ℝ J) : Continuous (fun s => F s p) := by
    apply continuous_finset_sum;intro x _
    apply Continuous.log _ (fun s => (ap s p hp x).ne')
    unfold atom;fun_prop
  have pc (s : ℝ) : ContinuousOn (F s) (stdSimplex ℝ J) := by
    apply continuousOn_finsetSum;intro x _
    apply ContinuousOn.log _ (fun p hp => (ap s p hp x).ne')
    apply Continuous.continuousOn;unfold atom smooth;fun_prop
  have cv (p : J → ℝ) (hp : p∈stdSimplex ℝ J) :
      QuasiconvexOn ℝ (Icc 0 K) (fun s => F s p) := by
    let G (s : ℝ) := ∏ x,atom c d (smooth δ p) s x
    have gp (s : ℝ) : 0 < G s := prod_pos (fun x _ => ap s p hp x)
    have form (s : ℝ) : F s p = Real.log (G s) := by
      exact (Real.log_prod (fun x _ => (ap s p hp x).ne')).symm
    have convex := (product_convex c d (smooth δ p)
      (fun x j => mul_nonneg (sp p hp j).le (cn x j))).quasiconvexOn
    refine quasiconvexOn_iff_le_max.mpr ⟨convex_Icc 0 K,?_⟩
    intro x _ y _ a b ha hb hab
    have le : G (a • x + b • y) ≤ max (G x) (G y) :=
      (quasiconvexOn_iff_le_max.mp convex).2 trivial trivial ha hb hab
    simp only [form]
    rcases le_total (G x) (G y) with l|l
    · exact (Real.log_le_log (gp _) (le.trans (max_le l le_rfl))).trans (le_max_right _ _)
    · exact (Real.log_le_log (gp _) (le.trans (max_le le_rfl l))).trans (le_max_left _ _)
  have cc (s : ℝ) : ConcaveOn ℝ (stdSimplex ℝ J) (F s) := by
    refine ⟨convex_stdSimplex ℝ J,?_⟩
    intro p hp q hq a b ha hb hab
    change a*(∑ x,_) + b*(∑ x,_) ≤ ∑ x,_
    rw [mul_sum,mul_sum,←sum_add_distrib];apply sum_le_sum;intro x _
    have eq : atom c d (smooth δ (a • p + b • q)) s x =
        a*atom c d (smooth δ p) s x + b*atom c d (smooth δ q) s x := by
      simp only [atom,smooth,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,←sum_add_distrib]
      apply sum_congr rfl;intro j _
      linear_combination -(δ/(Fintype.card J:ℝ)*c x j*Real.exp (s*d x j)) * hab
    rw [eq]
    exact strictConcaveOn_log_Ioi.concaveOn.2 (ap s p hp x) (ap s q hq x) ha hb hab
  exact Sion.exists_isSaddlePointOn (nonempty_Icc.mpr bound) (convex_Icc 0 K) isCompact_Icc
    (fun p hp => (sc p hp).continuousOn.lowerSemicontinuousOn) cv (convex_stdSimplex ℝ J)
    ⟨_,single_mem_stdSimplex ℝ (Classical.choice ‹Nonempty J›)⟩ (isCompact_stdSimplex ℝ J)
    (fun s _ => (pc s).upperSemicontinuousOn) (fun s _ => (cc s).quasiconcaveOn)

open Filter
open scoped Topology

theorem slope_at_min {f : ℝ → ℝ} {D s K : ℝ} (der : HasDerivAt f D s)
    (lo : 0≤s) (hi : s<K) (h : ∀ r ∈ Icc 0 K,f s≤f r) : 0≤D ∧ (s=0 ∨ D=0) := by
  have right : 0≤D := by
    apply ge_of_tendsto der.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds (sub_pos.mpr hi)).filter_mono nhdsWithin_le_nhds] with z hp hz
    change 0<z at hp
    exact mul_nonneg (inv_nonneg.mpr hp.le) (sub_nonneg.mpr (h _ ⟨by linarith, by linarith⟩))
  refine ⟨right,?_⟩
  rcases lo.eq_or_lt with he|hs
  · exact Or.inl he.symm
  right;apply le_antisymm _ right
  apply le_of_tendsto der.tendsto_slope_zero_left
  filter_upwards [self_mem_nhdsWithin,
    (eventually_gt_nhds (neg_neg_of_pos hs)).filter_mono nhdsWithin_le_nhds] with z hn hz
  change z<0 at hn
  exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hn.le)
    (sub_nonneg.mpr (h _ ⟨by linarith,by linarith⟩))

noncomputable def logSlope (c d : X → J → ℝ) (u : J → ℝ) (s : ℝ) :=
  ∑ x,(∑ j,u j*c x j*Real.exp (s*d x j)*d x j) / atom c d u s x

theorem logScore_deriv (c d : X → J → ℝ) (u : J → ℝ) (s : ℝ)
    (live : ∀ x,atom c d u s x≠0) : HasDerivAt (logScore c d u) (logSlope c d u s) s := by
  apply HasDerivAt.fun_sum;intro x _
  apply HasDerivAt.log _ (live x)
  apply HasDerivAt.fun_sum;intro j _
  have g := (((hasDerivAt_id s).mul_const (d x j)).exp).const_mul (u j*c x j)
  convert g using 1 <;> simp [mul_assoc]

theorem saddle_with_budget [Nonempty X] (c d : X → J → ℝ) (cn : ∀ x j,0≤c x j)
    (cb : ∀ x j,c x j≤1) (t : ℝ) (guesser : ∀ x,∃ j,c x j=1 ∧ d x j=t)
    {δ K : ℝ} (pos : 0<δ) (small : δ≤1) (bound : 0≤K)
    (large : 1<(δ/Fintype.card J)*Real.exp (K*t)) :
    ∃ s ∈ Ico 0 K, ∃ p ∈ stdSimplex ℝ J,
      (∀ r ∈ Icc 0 K, ∀ q ∈ stdSimplex ℝ J,
        logScore c d (smooth δ q) s ≤ logScore c d (smooth δ p) r) ∧
      0≤logSlope c d (smooth δ p) s ∧ (s=0 ∨ logSlope c d (smooth δ p) s=0) := by
  classical
  have exists_live (x : X) : ∃ j,0<c x j := by
    obtain ⟨j,h,_⟩ := guesser x;exact ⟨j,by rw [h];norm_num⟩
  obtain ⟨s,hs,p,hp,saddle⟩ := fixed_histogram_saddle c d cn exists_live pos small bound
  have card : (0:ℝ)<Fintype.card J := by exact_mod_cast Fintype.card_pos
  have flo (j : J) : δ/Fintype.card J ≤ smooth δ p j :=
    le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr small) (hp.1 j))
  have sp (j : J) : 0<smooth δ p j := (div_pos pos card).trans_le (flo j)
  have pick (x : X) (r : ℝ) : (δ/Fintype.card J)*Real.exp (r*t) ≤ atom c d (smooth δ p) r x := by
    obtain ⟨j,hj,hj'⟩ := guesser x
    have le := single_le_sum (f:=fun i => smooth δ p i*c x i*Real.exp (r*d x i))
      (fun i _ => mul_nonneg (mul_nonneg (sp i).le (cn x i)) (Real.exp_nonneg _)) (mem_univ j)
    rw [hj,hj',mul_one] at le
    exact (mul_le_mul_of_nonneg_right (flo j) (Real.exp_nonneg _)).trans le
  have ap (r : ℝ) (x : X) : 0<atom c d (smooth δ p) r x :=
    (mul_pos (div_pos pos card) (Real.exp_pos _)).trans_le (pick x r)
  have high : 0<logScore c d (smooth δ p) K :=
    sum_pos (fun x _ => Real.log_pos (large.trans_le (pick x K))) univ_nonempty
  have norm : ∑ j,smooth δ p j = 1 := by
    simp [smooth,sum_add_distrib,←mul_sum,hp.2];field_simp;ring
  have low : logScore c d (smooth δ p) 0≤0 := by
    apply sum_nonpos;intro x _
    apply Real.log_nonpos (ap 0 x).le
    rw [←norm];unfold atom;simp only [zero_mul,Real.exp_zero,mul_one]
    exact sum_le_sum (fun j _ => mul_le_of_le_one_right (sp j).le (cb x j))
  have hi : s<K := by
    refine lt_of_le_of_ne hs.2 ?_;rintro rfl
    exact (not_lt_of_ge ((saddle 0 (left_mem_Icc.mpr bound) p hp).trans low)) high
  exact ⟨s,⟨hs.1,hi⟩,p,hp,saddle,slope_at_min
    (logScore_deriv c d (smooth δ p) s (fun x => (ap s x).ne')) hs.1 hi
    (fun r hr => saddle r hr p hp)⟩

#print axioms fixed_histogram_saddle
#print axioms saddle_with_budget
end QueryDiscount.Histogram
