import QueryHistogram
import QueryGroupedPrograms
namespace QueryDiscount.Histogram
open Finset
open scoped BigOperators
variable {R : Type} [Fintype R]
abbrev ok (c : R → Bool) := { j : R // c j=true }

noncomputable def den (w : R → ℝ) (c : R → Bool) (d : R → ℕ) (s : ℝ) :=
  ∑ j : ok c,w j.val*Real.exp (-s*d j.val)
noncomputable def law (w : R → ℝ) (c : R → Bool) (d : R → ℕ) (s : ℝ) (j : ok c) :=
  w j.val*Real.exp (-s*d j.val)/den w c d s
noncomputable def meanDepth (w : R → ℝ) (c : R → Bool) (d : R → ℕ) (s : ℝ) :=
  ∑ j : ok c,law w c d s j*d j.val

theorem bool_sum (c : R → Bool) (f : R → ℝ) :
    (∑ j,(if c j then 1 else 0)*f j) = ∑ j : ok c,f j.val := by
  classical
  have eq := Fintype.sum_subtype_add_sum_subtype (fun j => c j=true) (fun j => if c j then f j else 0)
  have h₁ (j : ok c) : (if c j.val then f j.val else 0)=f j.val := if_pos j.property
  have h₀ (j : {j : R // ¬c j=true}) : (if c j.val then f j.val else 0)=0 := if_neg j.property
  simpa only [ite_mul,one_mul,zero_mul,h₁,h₀,sum_const_zero,add_zero] using eq.symm

theorem row_certificate (w : R → ℝ) (wp : ∀j,0<w j) (wn : ∑ j,w j=1)
    (c : R → Bool) (d : R → ℕ) (guess : ok c) (dg : d guess.val=0)
    (s t : ℝ) (sp : 0≤s) :
    0<den w c d s ∧ den w c d s≤1 ∧
    (∀j,0<law w c d s j) ∧ (∑ j,law w c d s j)=1 ∧
    w guess.val≤law w c d s guess ∧
    (∀j : ok c,w j.val=den w c d s*Real.exp (s*d j.val)*law w c d s j) ∧
    (∑ j,w j*(if c j then 1 else 0)*Real.exp (s*(t-d j)))=Real.exp (s*t)*den w c d s ∧
    (∑ j,w j*(if c j then 1 else 0)*Real.exp (s*(t-d j))*(t-d j))/
      (∑ j,w j*(if c j then 1 else 0)*Real.exp (s*(t-d j)))=t-meanDepth w c d s := by
  classical
  let V := den w c d s
  have pos : 0<V := sum_pos' (fun j _ => (mul_pos (wp j.val) (Real.exp_pos _)).le)
    ⟨guess,mem_univ _,mul_pos (wp _) (Real.exp_pos _)⟩
  have le : V≤1 := by
    calc
      _ ≤ ∑ j : ok c,w j.val := sum_le_sum (fun j _ => mul_le_of_le_one_right (wp _).le
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr sp) (Nat.cast_nonneg _))))
      _ = ∑ j,(if c j then 1 else 0)*w j := (bool_sum c w).symm
      _ ≤ ∑ j,w j := sum_le_sum (fun j _ => by split <;> simp [(wp j).le])
      _ = 1 := wn
  have norm : (∑ j,law w c d s j)=1 := by unfold law;rw [←sum_div];exact div_self pos.ne'
  have rel (j : ok c) : w j.val=V*Real.exp (s*d j.val)*law w c d s j := by
    unfold law
    change _ = _*(_/V)
    field_simp [pos.ne'];rw [mul_assoc,←Real.exp_add];ring_nf;simp
  have form (f : R→ℝ) : ∑ j,w j*(if c j then 1 else 0)*Real.exp (s*(t-d j))*f j =
      (Real.exp (s*t)*V)*∑ j : ok c,law w c d s j*f j.val := by
    calc
      _ = ∑ j : ok c,w j.val*Real.exp (s*(t-d j.val))*f j.val := by
        rw [←bool_sum c (fun j => w j*Real.exp (s*(t-d j))*f j)]
        apply sum_congr rfl;intro _ _;ring
      _ = _ := by
        rw [mul_sum];apply sum_congr rfl;intro j _
        have e : Real.exp (s*(t-d j.val))=Real.exp (s*t)*Real.exp (-s*d j.val) := by
          rw [←Real.exp_add];congr 1;ring
        rw [e];unfold law;change _ = _*(_/V*_)
        field_simp [pos.ne'] <;> ring
  have denom : (∑ j,w j*(if c j then 1 else 0)*Real.exp (s*(t-d j)))=Real.exp (s*t)*V := by
    simpa only [mul_one,norm] using form (fun _ => 1)
  refine ⟨pos,le,fun j => div_pos (mul_pos (wp _) (Real.exp_pos _)) pos,norm,?_,rel,denom,?_⟩
  · simp only [law,dg,Nat.cast_zero,mul_zero,Real.exp_zero,mul_one]
    apply (le_div_iff₀ pos).mpr;exact mul_le_of_le_one_right (wp _).le le
  rw [form (fun j => t-(d j:ℝ)),denom,mul_div_cancel_left₀ _ (mul_pos (Real.exp_pos _) pos).ne']
  simp_rw [mul_sub,sum_sub_distrib,←sum_mul,norm,one_mul];rfl
#print axioms row_certificate
end QueryDiscount.Histogram
