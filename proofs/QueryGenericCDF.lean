import QueryGenericTilt

namespace QueryDiscount.GenericCDF
open Finset RiskMoment GenericTilt
open scoped BigOperators
variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z]

noncomputable def cdf (M : Model X Q Z) (d : X→ℝ) (n : ℕ) (u : ℝ) :=
  ∑w : Fin n→X, if (∑i,d (w i))≤u then (∏i,M.mass (w i)) else 0

theorem upper (M : Model X Q Z) (positive : ∀x,0<M.mass x) (norm : ∑x,M.mass x=1)
    (d : X→ℝ) (opt : ∀T∈catalogue Q Z (Fintype.card X), Exact M univ T →
      (∀x,(T.depth M.test x:ℝ)=d x) ∨ ∑x,M.mass x*d x < ∑x,M.mass x*T.depth M.test x) :
    ∃s : ℝ,0<s ∧ ∀n (P : Tree (Fin n×Q) (Fin n→Z)) (b z : ℝ)
      (_cap : ∀w,(P.depth (copies M (Fin n)).test w:ℝ)≤b),
      successMass (copies M (Fin n)) univ P ≤ cdf M d n (b+z)+Real.exp (-s*z) := by
  classical
  obtain ⟨s,sp,upper⟩ := product M positive norm d opt
  refine ⟨s,sp,?_⟩
  intro n P b z cap
  let L := copies M (Fin n)
  let c (w : Fin n→X) := ∑i,d (w i)
  let u (w : Fin n→X) := ∏i,M.mass (w i)
  let g (w : Fin n→X) := if L.valid w (P.output L.test w) then u w*Real.exp (s*(c w-P.depth L.test w)) else 0
  have bound : (∑w,g w)≤1 := upper n P
  have pos (w) : 0≤u w := prod_nonneg (fun _ _ => M.nonneg _)
  have each (w : Fin n→X) : accepted L P w ≤ (if c w≤b+z then u w else 0)+Real.exp (-s*z)*g w := by
    change (if L.valid w (P.output L.test w) then u w else 0)≤_
    by_cases ok : L.valid w (P.output L.test w)=true
    · simp only [ok,ite_true,g]
      by_cases short : c w≤b+z
      · rw [if_pos short]
        exact le_add_of_nonneg_right (mul_nonneg (Real.exp_nonneg _) (mul_nonneg (pos _) (Real.exp_nonneg _)))
      · rw [if_neg short,zero_add,mul_left_comm,←Real.exp_add]
        apply le_mul_of_one_le_right (pos _)
        apply Real.one_le_exp
        have steps := cap w
        change (P.depth L.test w:ℝ)≤b at steps
        nlinarith [mul_nonneg sp.le (show 0≤c w-b-z by linarith [lt_of_not_ge short]),
          mul_nonneg sp.le (sub_nonneg.mpr steps)]
    · have miss : L.valid w (P.output L.test w)=false := Bool.eq_false_iff.mpr ok
      simp only [g,miss,Bool.false_eq_true,ite_false,mul_zero,add_zero]
      split <;> first | exact pos _ | exact le_rfl
  have sum := sum_le_sum (s:=univ) (fun w _ => each w)
  rw [sum_add_distrib,←mul_sum] at sum
  exact sum.trans (add_le_add_right ((mul_le_mul_of_nonneg_left bound (Real.exp_nonneg _)).trans_eq (mul_one _)) _)

theorem lower (M : Model X Q Z) (T : Tree Q Z) (exactT : Exact M univ T)
    (n b : ℕ) : ∃P : Tree (Fin n×Q) (Fin n→Z),
      (∀w,P.depth (copies M (Fin n)).test w≤b) ∧
        cdf M (fun x => T.depth M.test x) n b ≤ successMass (copies M (Fin n)) univ P := by
  classical
  let L := copies M (Fin n)
  let C := separate n (fun _ => T)
  let z := fun _ : Fin n => Classical.choice ‹Nonempty Z›
  refine ⟨C.cut z b,cut_depth _ _ _ _ ,?_⟩
  apply sum_le_sum;intro w _
  by_cases short : (∑i : Fin n,(T.depth M.test (w i):ℝ))≤b
  · rw [if_pos short]
    have room : C.depth L.test w≤b := by
      rw [show C.depth L.test w=_ from separate_depth M n _ w]
      exact_mod_cast short
    have out := cut_output L.test z b C w room
    rw [show C.output L.test w=_ from separate_output M n _ w] at out
    have win : L.valid w ((C.cut z b).output L.test w)=true := by
      rw [out];simpa [L,copies] using (show ∀i,M.valid (w i) (T.output M.test (w i))=true from fun i => exactT _ (mem_univ _))
    change _ ≤ (if L.valid w ((C.cut z b).output L.test w) then L.mass w else 0)
    rw [if_pos win];rfl
  · rw [if_neg short]
    unfold accepted;split <;> first | exact L.nonneg _ | exact le_rfl

#print axioms upper
#print axioms lower
end QueryDiscount.GenericCDF
