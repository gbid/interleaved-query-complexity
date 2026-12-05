import QueryPlantDefect
namespace QueryDiscount.Plant
open Finset
open scoped BigOperators
abbrev R := Fin 8
def either (j c : Bool) (yes no : Tree Q Bool) : Tree Q Bool :=
  .ask (j,c) yes (.ask (j,!c) yes no)
def order (r : R) : Tree Q Bool :=
  let j := r.val.testBit 0
  either j (r.val.testBit 1) (either (!j) (r.val.testBit 2) (.leaf true) (.leaf false)) (.leaf false)
def template (r : R) := 2+(r.val.testBit 1).toNat+(r.val.testBit 2).toNat
def critical (x : X) := (xor (x (false,false)) (x (false,true))) && (xor (x (true,false)) (x (true,true)))
def index (x : X) : Fin 16 := ⟨(Bool.toNat (x (false,false))+2*(x (false,true)).toNat+
  4*(x (true,false)).toNat+8*(x (true,true)).toNat)%16, Nat.mod_lt _ (by decide)⟩
def table : Fin 16→R→R := ![![0,1,2,3,4,5,6,7],
  ![1,3,5,7,0,4,2,6],
  ![1,3,5,7,2,6,0,4],
  ![1,3,5,7,0,2,4,6],
  ![0,2,4,6,1,5,3,7],
  ![0,1,2,3,4,5,6,7],
  ![2,5,0,1,6,7,3,4],
  ![0,1,2,5,3,4,6,7],
  ![0,2,4,6,3,7,1,5],
  ![3,4,0,1,6,7,2,5],
  ![6,7,2,3,4,5,0,1],
  ![3,4,6,7,0,1,2,5],
  ![0,2,4,6,1,3,5,7],
  ![0,1,3,4,2,5,6,7],
  ![2,5,6,7,0,1,3,4],
  ![0,1,2,3,4,5,6,7]]
theorem table_inj : ∀ (x : X) (r s : R), table (index x) r = table (index x) s → r = s := by decide
theorem table_dom : ∀x r,(order (table (index x) r)).depth test x≤template r := by decide
theorem table_strict : ∀x,critical x=false→∃r,(order (table (index x) r)).depth test x<template r := by decide
theorem order_valid : ∀r x,(order r).output test x=answer x := by decide
theorem critical_true : ∀x,critical x=true→answer x=true := by decide
noncomputable def couple (x : X) : Equiv.Perm R :=
  Equiv.ofBijective (table (index x)) (Finite.injective_iff_bijective.mp fun _ _ => table_inj x _ _)
theorem couple_apply (x : X) (r : R) : couple x r=table (index x) r := rfl
noncomputable def moment (x : X) (s : ℝ) := (∑r : R,Real.exp (s*((order r).depth test x:ℝ)))/8
noncomputable def hardMoment (s : ℝ) := (∑r : R,Real.exp (s*(template r:ℝ)))/8
theorem moment_dom (x : X) {s : ℝ} (sp : 0≤s) : moment x s≤hardMoment s := by
  unfold moment hardMoment;rw [←Equiv.sum_comp (couple x) (fun r => Real.exp (s*((order r).depth test x:ℝ)))]
  exact div_le_div_of_nonneg_right (sum_le_sum (fun r _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (table_dom x r)) sp))) (by norm_num)
theorem moment_gap (x : X) (hx : critical x=false) {s : ℝ} (sp : 0<s) : moment x s<hardMoment s := by
  unfold moment hardMoment;rw [←Equiv.sum_comp (couple x) (fun r => Real.exp (s*((order r).depth test x:ℝ)))]
  apply div_lt_div_of_pos_right _ (by norm_num)
  obtain ⟨j,h⟩ := table_strict x hx
  exact sum_lt_sum (fun r _ => Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (table_dom x r)) sp.le))
    ⟨j,mem_univ _,Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr h) sp)⟩
theorem prior_gap (p : X→ℝ) (nn : ∀x,0≤p x) (norm : ∑x,p x=1)
    (out : ∃x,0<p x ∧ critical x=false) {s : ℝ} (sp : 0<s) :
    (∑x,p x*moment x s)<hardMoment s := by
  rw [←one_mul (hardMoment s),←norm,sum_mul]
  obtain ⟨j,pos,hj⟩ := out
  exact sum_lt_sum (fun x _ => mul_le_mul_of_nonneg_left (moment_dom x sp.le) (nn x))
    ⟨j,mem_univ _,mul_lt_mul_of_pos_left (moment_gap j hj sp) pos⟩
#print axioms prior_gap
end QueryDiscount.Plant
