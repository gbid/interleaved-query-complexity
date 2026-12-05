import QueryEndpoint
import Mathlib.Topology.Order.Lattice

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z K : Type}

theorem active_direction (S : Finset K) (ne : S.Nonempty) (F : K → ℝ → ℝ) (D : K → ℝ)
    (der : ∀ i ∈ S,HasDerivAt (F i) (D i) 0) (v : ℝ)
    (base : ∀ i ∈ S,F i 0 ≤ v)
    (minimum : ∀ᶠ h in 𝓝[>] (0:ℝ),v ≤ S.sup' ne (fun i => F i h)) :
    ∃ i ∈ S,F i 0 = v ∧ 0 ≤ D i := by
  classical
  by_contra! contra
  have sm (i : K) (hi : i ∈ S) : ∀ᶠ h in 𝓝[>] (0:ℝ),F i h < v := by
    rcases (base i hi).lt_or_eq with lower|equal
    · exact ((der i hi).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const lower
    have slopes := (der i hi).tendsto_slope_zero_right.eventually_lt_const (contra i hi equal)
    filter_upwards [slopes,(show ∀ᶠ h in 𝓝[>] (0:ℝ),0<h from self_mem_nhdsWithin)] with h hs hp
    simp only [zero_add,smul_eq_mul,equal] at hs
    have hn := (mul_neg_iff.mp hs).resolve_right (by intro a;linarith [inv_pos.mpr hp,a.1])
    linarith [hn.2]
  obtain ⟨h,hh,hm⟩ := (((eventually_all_finset S).mpr sm).and minimum).exists
  obtain ⟨i,hi,eq⟩ := S.exists_mem_eq_sup' ne (fun i => F i h)
  exact (hh i hi).not_ge (eq ▸ hm)

noncomputable def slopeSum (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) (t s : ℝ) :=
  ∑ x ∈ U,accepted M T x*Real.exp (s*(t-T.depth M.test x))*(t-T.depth M.test x)

theorem tilted_at (M : Model X Q Z) (U : Finset X) (T : Tree Q Z) (t s : ℝ) :
    HasDerivAt (tilted M U T t) (slopeSum M U T t s) s := by
  apply HasDerivAt.fun_sum
  intro x _
  let b := t - (T.depth M.test x:ℝ)
  have H := (((hasDerivAt_id s).mul_const b).exp).const_mul (accepted M T x)
  convert H using 1 <;> simp [b,mul_assoc]

variable [Fintype Q] [Fintype Z] [Nonempty Z]
noncomputable def envelope (M : Model X Q Z) (U : Finset X) (t s : ℝ) :=
  (catalogue Q Z U.card).sup' (cat_nonempty _) (fun T => tilted M U T t s)

theorem envelope_formula (M : Model X Q Z) (U : Finset X) (t s : ℝ) :
    envelope M U t s = Real.exp (s*t)*value M (Real.exp (-s)) U := by
  apply le_antisymm
  · apply sup'_le _ _;intro T ht;rw [tilted_score]
    exact mul_le_mul_of_nonneg_left (score_le M _ U ht) (Real.exp_nonneg _)
  · obtain ⟨T,ht,eq⟩ := value_eq M (Real.exp (-s)) U
    rw [eq,←tilted_score];exact le_sup' (fun T => tilted M U T t s) ht

theorem minimizing_discount (M : Model X Q Z) (U : Finset X) {t : ℝ} (tp : 0<t)
    (z : Z) (someMass : 0 < ∑ x ∈ U,accepted M (.leaf z) x) :
    ∃ s : ℝ, 0 ≤ s ∧ 0 < envelope M U t s ∧ (∀ r : ℝ,0≤r → envelope M U t s ≤ envelope M U t r) ∧
      ∃ A ∈ catalogue Q Z U.card, ∃ B ∈ catalogue Q Z U.card,
      tilted M U A t s = envelope M U t s ∧ tilted M U B t s = envelope M U t s ∧
      0 ≤ slopeSum M U A t s ∧ (s=0 ∨ slopeSum M U B t s ≤ 0) := by
  classical
  let S := catalogue Q Z U.card
  let μ := ∑ x ∈ U,accepted M (.leaf z) x
  let E := envelope M U t
  have cont : Continuous E :=
    Continuous.finset_sup'_apply (cat_nonempty _) (fun T _ => continuous_iff_continuousAt.mpr
      fun s => (tilted_at M U T t s).continuousAt)
  have big (s : ℝ) : μ*Real.exp (s*t) ≤ E s := by
    have l := le_sup' (fun T => tilted M U T t s) (leaf_mem (Q:=Q) z U.card)
    change tilted M U (.leaf z) t s ≤ E s at l
    calc
      _ = tilted M U (.leaf z) t s := by simp [tilted,Tree.depth,μ,←sum_mul]
      _ ≤ _ := l
  let R := (|E 0|/μ+1)/t
  have rp : 0 ≤ R := by dsimp [R];positivity
  obtain ⟨s,hs,opt⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr rp) cont.continuousOn
  have global (r : ℝ) (pr : 0≤r) : E s ≤ E r := by
    by_cases small : r≤R
    · exact opt ⟨pr,small⟩
    have g := Real.add_one_le_exp (r*t)
    have le : |E 0|/μ+1 < r*t := (div_lt_iff₀ tp).mp (lt_of_not_ge small)
    have cancel := div_mul_cancel₀ |E 0| someMass.ne'
    apply (opt (Set.left_mem_Icc.mpr rp)).trans
    apply le_trans _ (big r)
    nlinarith [mul_lt_mul_of_pos_right le someMass,mul_le_mul_of_nonneg_left g someMass.le,le_abs_self (E 0)]
  have right (v : ℝ) (side : ∀ᶠ h in 𝓝[>] (0:ℝ),0 ≤ s+h*v) :
      ∃ A ∈ S,tilted M U A t s = E s ∧ 0 ≤ slopeSum M U A t s*v := by
    let F (A : Tree Q Z) (h : ℝ) := tilted M U A t (s+h*v)
    have der (A : Tree Q Z) (_ : A ∈ S) : HasDerivAt (F A) (slopeSum M U A t s*v) 0 := by
      have inside := ((hasDerivAt_id (0:ℝ)).mul_const v).const_add s
      have outer : HasDerivAt (tilted M U A t) (slopeSum M U A t s) (s+0*v) := by simpa using tilted_at M U A t s
      simpa [F,Function.comp_def] using outer.comp 0 (by simpa using inside : HasDerivAt (fun h => s+h*v) v 0)
    have base (A : Tree Q Z) (ha : A ∈ S) : F A 0 ≤ E s := by
      simp only [F,zero_mul,add_zero];exact le_sup' (fun T => tilted M U T t s) ha
    have mm : ∀ᶠ h in 𝓝[>] (0:ℝ),E s ≤ S.sup' (cat_nonempty _) (fun A => F A h) :=
      side.mono (fun h ph => global _ ph)
    simpa [F] using active_direction S (cat_nonempty _) F _ der (E s) base mm
  have plus : ∀ᶠ h in 𝓝[>] (0:ℝ),0 ≤ s+h*1 := by
    filter_upwards [(show ∀ᶠ h in 𝓝[>] (0:ℝ),0<h from self_mem_nhdsWithin)] with h ph
    linarith [hs.1]
  obtain ⟨A,ha,ea,da⟩ := right 1 plus
  refine ⟨s,hs.1,lt_of_lt_of_le (mul_pos someMass (Real.exp_pos _)) (big s),global,A,ha,?_⟩
  rcases hs.1.eq_or_lt with zero|ps
  · exact ⟨A,ha,ea,ea,by simpa using da,Or.inl zero.symm⟩
  · have minus : ∀ᶠ h in 𝓝[>] (0:ℝ),0 ≤ s+h*(-1) := by
      filter_upwards [(eventually_lt_nhds ps).filter_mono nhdsWithin_le_nhds] with h ph
      linarith
    obtain ⟨B,hb,eb,db⟩ := right (-1) minus
    exact ⟨B,hb,ea,eb,by simpa using da,Or.inr (by linarith)⟩

#print axioms minimizing_discount
end QueryDiscount
