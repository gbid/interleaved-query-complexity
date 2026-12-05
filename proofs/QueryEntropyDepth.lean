import QueryEntropyUnfold

namespace QueryDiscount.EntropyDepth
open Finset Set EntropyTree EntropyUnfold
open scoped BigOperators

noncomputable def depth : Game→ℕ
  | .done => 0
  | .node _ _ kids => 1+Finset.univ.inf' Finset.univ_nonempty (fun a =>
      max (depth (kids a true)) (depth (kids a false)))

theorem feasible (G : Game) : ∃c : ℝ,Robust G (depth G) c := by
  induction G with
  | done => exact ⟨0,by simp [Robust,depth]⟩
  | node n p kids ih =>
    classical
    choose k hk using ih
    let pick (a : Fin (n+1)) : Bool := decide (depth (kids a false)≤depth (kids a true))
    let q (a : Fin (n+1)) (b : Bool) : ℝ := if b=pick a then 1 else 0
    let c (a : Fin (n+1)) := Real.log (1 / p a (pick a))+k a (pick a)
    let top := max 0 (Finset.univ.sup' Finset.univ_nonempty c)
    refine ⟨top,Nat.cast_nonneg _,le_max_left ..,fun a => ?_⟩
    have largest : max (depth (kids a true)) (depth (kids a false))=depth (kids a (pick a)) := by
      by_cases h : depth (kids a false)≤depth (kids a true)
      · simp [pick,h]
      · simp [pick,h,le_of_not_ge h]
    refine ⟨q a,fun b => (depth (kids a b):ℝ),k a,fun b => by simp [q];split <;> norm_num,
      by simp [q],fun b _ => hk a b,?_,?_⟩
    · have h := Finset.inf'_le (s:=Finset.univ) (fun i => max (depth (kids i true)) (depth (kids i false))) (mem_univ a)
      rw [largest] at h
      simpa [depth,q,Finset.sum_ite_eq'] using (show (1:ℝ)+(Finset.univ.inf' Finset.univ_nonempty (fun i => max (depth (kids i true)) (depth (kids i false))):ℕ)≤1+(depth (kids a (pick a)):ℝ) from by exact_mod_cast Nat.add_le_add_left h 1)
    · have small : c a≤top := (le_sup' c (mem_univ a)).trans (le_max_right ..)
      simpa [q,Finset.sum_ite_eq',c,ite_mul] using small

theorem upper (G : Game) {w c : ℝ} (h : Robust G w c) : w≤depth G := by
  induction G generalizing w c with
  | done => rw [h.1];simp [depth]
  | node n p kids ih =>
    classical
    obtain ⟨a,_,eq⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty
      (fun a : Fin (n+1) => max (depth (kids a true)) (depth (kids a false)))
    obtain ⟨q,v,k,qp,qn,sub,wk,ent⟩ := h.2.2 a
    let B := max (depth (kids a true)) (depth (kids a false))
    have cap (b : Bool) : depth (kids a b)≤B := by cases b <;> first | exact le_max_left .. | exact le_max_right ..
    have row (b : Bool) : q b*v b≤q b*B := by
      by_cases pos : 0<q b
      · exact mul_le_mul_of_nonneg_left ((ih a b (sub b pos)).trans (Nat.cast_le.mpr (cap b))) (qp b)
      · have zero := le_antisymm (le_of_not_gt pos) (qp b);simp [zero]
    have sum := sum_le_sum (s:=Finset.univ) (fun b _ => row b)
    rw [←sum_mul,qn,one_mul] at sum
    simp only [depth,Nat.cast_add,Nat.cast_one,eq]
    exact wk.trans (add_le_add_right sum 1)

#print axioms feasible
#print axioms upper
end QueryDiscount.EntropyDepth
