import QueryRiskMoment
import Mathlib.Topology.Order.IntermediateValue

namespace QueryDiscount.BlockTilt
open Finset Set
open scoped BigOperators
variable {X : Type} [Fintype X]

/-- Every finite cost distribution with a uniform lower bound on tilted moments
admits a positive law paying the required work at the corresponding entropy. -/
theorem law (p d : X → ℝ) (hp : ∀x,0<p x) (total : ∑x,p x=1)
    (b K : ℝ) (above : ∃x,b<d x) (mom : ∀s:ℝ,0≤s → Real.exp (-K) ≤ ∑x,p x*Real.exp (s*(d x-b))) :
    ∃q : X → ℝ, (∀x,0<q x) ∧ (∑x,q x=1) ∧ b≤∑x,q x*d x ∧
      (∑x,q x*Real.log (q x/p x)) ≤ K := by
  classical
  by_cases large : b ≤ ∑x,p x*d x
  · have h := mom 0 (by norm_num)
    simp [total] at h
    exact ⟨p,hp,total,large,by simpa [(hp _).ne'] using h⟩
  let c (x : X) := d x-b
  let G (s : ℝ) := ∑ x,p x*Real.exp (s*c x)*c x
  have gzero : G 0 < 0 := by
    simpa [G,c,mul_sub,sum_sub_distrib,←sum_mul,total] using (sub_neg.mpr (lt_of_not_ge large))
  obtain ⟨y,hy⟩ := above
  have a : 0<c y := sub_pos.mpr hy
  let R := (-G 0)/(p y*(c y)^2)
  have rp : 0≤R := div_nonneg (by linarith) (mul_nonneg (hp y).le (sq_nonneg _))
  let inc (x : X) := p x*(Real.exp (R*c x)-1)*c x
  have incpos (x : X) : 0 ≤ inc x := by
    by_cases h : 0 ≤ c x
    · exact mul_nonneg (mul_nonneg (hp x).le (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg rp h)))) h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (hp x).le (sub_nonpos.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos rp (le_of_not_ge h)))))
        (le_of_not_ge h)
  have gain : -G 0 ≤ inc y := by
    have e := Real.add_one_le_exp (R*c y)
    have f := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (show R*c y ≤ Real.exp (R*c y)-1 by linarith) (hp y).le) a.le
    have den : p y*(c y)^2 ≠ 0 := by exact mul_ne_zero (hp y).ne' (pow_ne_zero _ a.ne')
    have id : p y*(R*c y)*c y = -G 0 := by dsimp [R];field_simp [(hp y).ne',a.ne']
    exact id ▸ f
  have rg : G R = G 0 + ∑x,inc x := by
    simp only [G,zero_mul,Real.exp_zero,mul_one,←sum_add_distrib,inc]
    apply sum_congr rfl;intro x _;ring
  have gpos : 0 ≤ G R := by
    have l := single_le_sum (s:=univ) (fun x _ => incpos x) (mem_univ y)
    linarith
  have cont : Continuous G := by dsimp [G];fun_prop
  obtain ⟨s,hs,eq⟩ := intermediate_value_Icc rp cont.continuousOn
    (show (0:ℝ)∈Icc (G 0) (G R) from ⟨gzero.le,gpos⟩)
  let H := ∑x,p x*Real.exp (s*c x)
  have Hlarge : Real.exp (-K) ≤ H := mom s hs.1
  have Hpos : 0<H := (Real.exp_pos _).trans_le Hlarge
  let q (x : X) := p x*Real.exp (s*c x)/H
  have qpos (x : X) : 0<q x := div_pos (mul_pos (hp _) (Real.exp_pos _)) Hpos
  have norm : ∑x,q x=1 := by dsimp [q];rw [←sum_div];exact div_self Hpos.ne'
  have center : ∑x,q x*c x=0 := by
    have term (x : X) : q x*c x=(p x*Real.exp (s*c x)*c x)/H := by dsimp [q];ring
    simp_rw [term];rw [←sum_div,show (∑x,p x*Real.exp (s*c x)*c x)=0 from eq,zero_div]
  have work : ∑x,q x*d x=b := by
    simpa [c,mul_sub,sum_sub_distrib,←sum_mul,norm,sub_eq_zero] using center
  have like (x : X) : Real.log (q x/p x)=s*c x-Real.log H := by
    rw [show q x/p x=Real.exp (s*c x)/H by dsimp [q];field_simp [(hp x).ne']]
    rw [Real.log_div (Real.exp_ne_zero _) Hpos.ne',Real.log_exp]
  refine ⟨q,qpos,norm,work.ge,?_⟩
  simp_rw [like,mul_sub,mul_left_comm (q _) s,sum_sub_distrib,←mul_sum,←sum_mul,center,norm]
  have lower := Real.log_le_log (Real.exp_pos _) Hlarge
  rw [Real.log_exp] at lower
  linarith

#print axioms law
end QueryDiscount.BlockTilt
