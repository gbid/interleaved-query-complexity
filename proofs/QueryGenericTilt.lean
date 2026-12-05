import QueryRiskMoment
import QueryAchieve

namespace QueryDiscount.GenericTilt
open Finset Filter RiskMoment
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z]

noncomputable def tilted (M : Model X Q Z) (d : X→ℝ) (s : ℝ) : Model X Q Z :=
  { M with mass := fun x => M.mass x*Real.exp (s*d x),
           nonneg := fun x => mul_nonneg (M.nonneg x) (Real.exp_nonneg _) }

noncomputable def localScore (M : Model X Q Z) (d : X→ℝ) (T : Tree Q Z) (s : ℝ) :=
  ∑x,if M.valid x (T.output M.test x) then M.mass x * Real.exp (s*(d x-T.depth M.test x)) else 0

theorem score_eq (M : Model X Q Z) (d : X→ℝ) (T : Tree Q Z) (s : ℝ) :
    score (tilted M d s) (Real.exp (-s)) univ T=localScore M d T s := by
  unfold score localScore
  apply sum_congr rfl;intro x _
  change (if M.valid x (T.output M.test x) then M.mass x*Real.exp (s*d x)*(Real.exp (-s))^(T.depth M.test x) else 0)=_
  split <;> try rfl
  rw [←Real.exp_nat_mul, mul_assoc,←Real.exp_add]
  congr 2;ring

theorem candidate_window (M : Model X Q Z) (positive : ∀x,0<M.mass x) (norm : ∑x,M.mass x=1)
    (d : X→ℝ) (T : Tree Q Z) (opt : Exact M univ T →
      (∀x,(T.depth M.test x:ℝ)=d x) ∨ ∑x,M.mass x*d x < ∑x,M.mass x*T.depth M.test x) :
    ∀ᶠ s in 𝓝[>] (0:ℝ), localScore M d T s≤1 := by
  classical
  by_cases exactT : Exact M univ T
  · have corr (x) := exactT x (mem_univ _)
    rcases opt exactT with same | worse
    · exact Eventually.of_forall (fun s => by simp [localScore,corr,same,norm])
    · have neg : (∑x,M.mass x*(d x-T.depth M.test x))<0 := by
        simp_rw [mul_sub,sum_sub_distrib];linarith
      filter_upwards [moment_small univ M.mass (fun x => d x-T.depth M.test x) norm neg] with s small
      simpa [localScore,corr] using small.le
  · have missed : ∃x,M.valid x (T.output M.test x)=false := by
      by_contra! h
      exact exactT (fun x _ => by cases e : M.valid x (T.output M.test x) <;> simp_all)
    obtain ⟨x,miss⟩ := missed
    have zero : localScore M d T 0 < 1 := by
      rw [←norm]
      unfold localScore
      apply sum_lt_sum
      · intro y _;split <;> simp [M.nonneg]
      · exact ⟨x,mem_univ _,by simp [miss,positive]⟩
    have cont : Continuous (localScore M d T) := by
      unfold localScore
      apply continuous_finsetSum
      intro x _;split <;> fun_prop
    exact ((cont.continuousAt.eventually_lt_const zero).filter_mono nhdsWithin_le_nhds).mono (fun _ z => z.le)

theorem local_window (M : Model X Q Z) (positive : ∀x,0<M.mass x) (norm : ∑x,M.mass x=1)
    (d : X→ℝ) (opt : ∀T∈catalogue Q Z (Fintype.card X), Exact M univ T →
      (∀x,(T.depth M.test x:ℝ)=d x) ∨ ∑x,M.mass x*d x < ∑x,M.mass x*T.depth M.test x) :
    ∃s : ℝ,0<s ∧ value (tilted M d s) (Real.exp (-s)) univ ≤ 1 := by
  classical
  have candidate (T : Tree Q Z) (ht : T∈catalogue Q Z (Fintype.card X)) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), localScore M d T s≤1 := by
    exact candidate_window M positive norm d T (opt T ht)
  have both := (eventually_all_finset _).mpr candidate
  obtain ⟨s,h,sp⟩ := (both.and (show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin)).exists
  obtain ⟨T,ht,eq⟩ := value_eq (tilted M d s) (Real.exp (-s)) univ
  exact ⟨s,sp,eq ▸ (score_eq M d T s ▸ h T (by simpa using ht))⟩

noncomputable def weighted {n : ℕ} (M : Model X Q Z) (d : X→ℝ) (s : ℝ)
    (T : Tree (Fin n×Q) (Fin n→Z)) := ∑w : Fin n→X,
    if (copies M (Fin n)).valid w (T.output (copies M (Fin n)).test w) then
      (∏i,M.mass (w i))*Real.exp (s*((∑i,d (w i)) - T.depth (copies M (Fin n)).test w)) else 0

theorem product (M : Model X Q Z) (positive : ∀x,0<M.mass x) (norm : ∑x,M.mass x=1)
    (d : X→ℝ) (opt : ∀T∈catalogue Q Z (Fintype.card X), Exact M univ T →
      (∀x,(T.depth M.test x:ℝ)=d x) ∨ ∑x,M.mass x*d x < ∑x,M.mass x*T.depth M.test x) :
    ∃s : ℝ,0<s ∧ ∀n (T : Tree (Fin n×Q) (Fin n→Z)), weighted M d s T≤1 := by
  obtain ⟨s,sp,upper⟩ := local_window M positive norm d opt
  refine ⟨s,sp,fun n T => ?_⟩
  let P := tilted M d s
  have tensor := tensor_bound P (Real.exp_nonneg (-s)) (Real.exp_le_one_iff.mpr (by linarith))
    T (fun _ : Fin n => (univ : Finset X))
  have top : score (copies P (Fin n)) (Real.exp (-s)) univ T ≤ 1 := by
    apply (show score (copies P (Fin n)) (Real.exp (-s)) univ T≤(value P (Real.exp (-s)) univ)^n by simpa using tensor).trans
    exact pow_le_one₀ (value_nonneg _ _ _) upper
  apply le_trans _ top
  apply le_of_eq
  unfold weighted score
  apply sum_congr rfl;intro w _
  change (if (copies M (Fin n)).valid w (T.output (copies M (Fin n)).test w) then _ else 0)=
    (if (copies M (Fin n)).valid w (T.output (copies M (Fin n)).test w) then
      (∏i,M.mass (w i)*Real.exp (s*d (w i)))*(Real.exp (-s))^(T.depth (copies M (Fin n)).test w) else 0)
  split <;> try rfl
  rw [prod_mul_distrib,←Real.exp_sum,←mul_sum,←Real.exp_nat_mul,mul_assoc,←Real.exp_add]
  congr 2;ring

#print axioms local_window
#print axioms product
end QueryDiscount.GenericTilt
