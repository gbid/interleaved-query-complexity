import QueryTypePaths
namespace QueryTypes
open Finset
open scoped BigOperators
variable {J : Type} [Fintype J]

open Classical in
noncomputable def positiveAtoms (a : J → ℝ) := (univ:Finset J).filter (fun j => 0<a j)

theorem sum_on_positive (a f : J → ℝ) (an : ∀j,0≤a j) (zero : ∀j,a j=0 → f j=0) :
    (∑ i : positiveAtoms a, f i.val) = ∑ i,f i := by
  classical
  rw [sum_coe_sort]
  apply sum_subset (subset_univ _)
  intro j _ hj
  apply zero;apply le_antisymm _ (an j)
  exact le_of_not_gt fun p => hj (mem_filter.mpr ⟨mem_univ _,p⟩)

open Classical in
theorem finite_tilt (a : J → ℝ) (an : ∀j,0≤a j) (d : J → ℕ) {t s H : ℝ} (sp : 0≤s) (hp : 0<H)
    (norm : ∑ j,a j*Real.exp (s*(t-d j))=H)
    (slope : 0 ≤ ∑ j,a j*Real.exp (s*(t-d j))*(t-d j))
    (active : s=0 ∨ ∑ j,a j*Real.exp (s*(t-d j))*(t-d j)=0) :
    ∃ C : ℝ,0<C ∧ ∀ n : ℕ,0<n → H^n ≤ (n+1:ℝ)^(positiveAtoms a).card*C*
      ∑ x : Fin n → positiveAtoms a,if (∑i,(d (x i).val:ℝ)) ≤ t*n then ∏i,a (x i).val else 0 := by
  classical
  let S := positiveAtoms a
  let p (i : S) := a i.val*Real.exp (s*(t-d i.val))/H
  have pos (i : S) : 0<p i := div_pos (mul_pos (mem_filter.mp i.property).2 (Real.exp_pos _)) hp
  have nrm : ∑i,p i=1 := by
    unfold p;rw [←sum_div,sum_on_positive a (fun j => a j*Real.exp (s*(t-d j))) an (by intro j hz;simp [hz]),norm,div_self hp.ne']
  have ne : Nonempty S := by
    by_contra! h
    letI : IsEmpty S := h
    simp at nrm
  letI : Nonempty S := ne
  obtain ⟨j,_,ej⟩ := (univ:Finset S).exists_mem_eq_inf' univ_nonempty (fun i => d i.val)
  have least (i : S) : d j.val ≤ d i.val := ej ▸ inf'_le _ (mem_univ i)
  let V := H*Real.exp (-(s*t))
  have normalize (i : S) : a i.val = V*Real.exp (s*d i.val)*p i := by
    dsimp [V,p];rw [show s*(t-d i.val)=s*t+(-(s*d i.val)) by ring,Real.exp_add]
    rw [Real.exp_neg,Real.exp_neg];field_simp
  have mom : H*(t-∑ i : S,p i*d i.val) = ∑ j,a j*Real.exp (s*(t-d j))*(t-d j) := by
    have Hval (i : S) : H*p i=a i.val*Real.exp (s*(t-d i.val)) := by dsimp [p];field_simp
    calc
      _ = H*∑ i : S,p i*(t-d i.val) := by simp_rw [mul_sub,sum_sub_distrib,←sum_mul,nrm,one_mul];ring
      _ = ∑ i : S,a i.val*Real.exp (s*(t-d i.val))*(t-d i.val) := by
        rw [mul_sum];apply sum_congr rfl;intro i _;rw [←mul_assoc,Hval]
      _ = _ := sum_on_positive a (fun j => a j*Real.exp (s*(t-d j))*(t-d j)) an (by intro j hz;simp [hz])
  have avg : ∑i : S,p i*d i.val ≤ t := by rw [←mom] at slope;nlinarith
  have zero : s=0 ∨ ∑i : S,p i*d i.val = t := active.imp_right (by intro h;rw [←mom] at h;nlinarith)
  obtain ⟨C,c,lower⟩ := iid_tilted_lower p (fun i : S => a i.val) pos nrm (fun i => d i.val) j least t s V
    sp (mul_nonneg hp.le (Real.exp_nonneg _)) normalize avg zero
  have cancel : V*Real.exp (s*t)=H := by dsimp [V];rw [Real.exp_neg];field_simp
  refine ⟨C,c,?_⟩
  intro n np
  simpa only [cancel,Fintype.card_coe] using lower n np

#print axioms finite_tilt
end QueryTypes
