import QueryEntropyRaw
import QueryEntropyReach

namespace QueryDiscount.EntropyDispatch
open Finset Set Cert GridRecursion EntropyActions EntropyRaw
open scoped BigOperators
variable {X Q Z : Type} [Fintype Q] [Fintype Z] (M : Model X Q Z)
structure Row where
  cell : Finset X
  val : Point
  feasible : val∈body M cell

noncomputable def work (r : Row M) := max r.val.1 0

structure Move (r : Row M) (a : Q) where
  toRow : Bool→Row M
  prob : Bool→ℝ
  logD : Bool→ℝ
  box : ∀b,(toRow b).cell=child M r.cell a b
  smaller : ∀b,toRow b=r ∨ (toRow b).cell.card<r.cell.card
  nn : ∀b,0≤prob b
  norm : 0<localMass M r.cell → (∑b,prob b)=1
  mass : 0<localMass M r.cell → ∀b,localMass M r.cell*(prob b*Real.exp (-(logD b)))≤localMass M (toRow b).cell
  workDrift : 0<localMass M r.cell → work M r≤1+∑b,prob b*work M (toRow b)
  entDrift : 0<localMass M r.cell → (∑b,prob b*(logD b+(toRow b).val.2))≤r.val.2

theorem active (pos : ∀x,0<M.mass x) (r : Row M) (z : ¬known M r.cell) (a : Action M r.cell) : Nonempty (Move M r a.val) := by
  let _ : Nonempty (Action M r.cell) := ⟨a⟩
  obtain ⟨q,qp,qn,v,hv,w,c⟩ := (live M pos z _).mp r.feasible a
  let dest (b : Bool) : Row M := ⟨child M r.cell a.val b,v b,hv b⟩
  let ld (b : Bool) := Real.log (q b/nom M r.cell a b)
  refine ⟨⟨dest,q,ld,fun _ => rfl,fun b => Or.inr (a.property b),qp,fun _ => qn,?_,?_,fun _ => c⟩⟩
  · intro mass b
    change localMass M r.cell*(q b*Real.exp (-Real.log (q b/nom M r.cell a b)))≤localMass M (child M r.cell a.val b)
    by_cases zero : q b=0
    · simp [zero,localMass];exact sum_nonneg (fun x _ => M.nonneg x)
    · have nompos := (nominal M pos a).1 b
      rw [Real.exp_neg,Real.exp_log (div_pos (lt_of_le_of_ne (qp b) (Ne.symm zero)) nompos)]
      unfold nom
      apply le_of_eq;field_simp [zero,mass.ne']
  · intro _
    apply max_le
    · exact w.trans (add_le_add_right (sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (le_max_left ..) (qp b))) 1)
    · exact add_nonneg zero_le_one (sum_nonneg (fun b _ => mul_nonneg (qp b) (le_max_right ..)))

theorem passive (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U)) (r : Row M) (a : Q)
    (pass : known M r.cell ∨ ¬∀b,(child M r.cell a b).card<r.cell.card) : Nonempty (Move M r a) := by
  classical
  let C (b : Bool) := child M r.cell a b
  let dest (b : Bool) : Row M := if C b=r.cell then r else ⟨C b,(0,0),(geometry M pos exh _).origin⟩
  let q (b : Bool) := localMass M (C b)/localMass M r.cell
  have box (b) : (dest b).cell=C b := by by_cases e : C b=r.cell <;> simp [dest,e]
  have sub (b) : C b⊆r.cell := filter_subset .. 
  have qp (b) : 0≤q b := div_nonneg (sum_nonneg (fun x _ => M.nonneg x)) (sum_nonneg (fun x _ => M.nonneg x))
  have norm (m : 0<localMass M r.cell) : (∑b,q b)=1 := by simp only [q,C,Fintype.sum_bool,←add_div,mass_partition,div_self m.ne']
  refine ⟨⟨dest,q,fun _ => 0,box,?_,qp,norm,?_,?_,?_⟩⟩
  · intro b
    by_cases e : C b=r.cell
    · exact Or.inl (by simp [dest,e])
    · right;rw [box];exact card_lt_card (ssubset_of_subset_of_ne (sub b) e)
  · intro m b;rw [box];simp [q,m.ne',mul_div_cancel₀]
  · intro m
    by_cases k : known M r.cell
    · have w := (stopped M k _).mp r.feasible
      have eq : work M r=0 := max_eq_right w.1
      rw [eq];exact add_nonneg zero_le_one (sum_nonneg (fun b _ => mul_nonneg (qp b) (le_max_right ..)))
    · have bad := pass.resolve_left k
      push_neg at bad
      obtain ⟨b,hb⟩ := bad
      have eq : C b=r.cell := eq_of_subset_of_card_le (sub b) hb
      have qb : q b=1 := by simp [q,eq,m.ne']
      have de : dest b=r := by simp [dest,eq]
      have h := single_le_sum (s:=Finset.univ) (f:=fun i => q i*work M (dest i))
        (fun i _ => mul_nonneg (qp i) (le_max_right ..)) (mem_univ b)
      rw [qb,de,one_mul] at h;linarith
  · intro m
    have cap (b) : (dest b).val.2≤r.val.2 := by
      by_cases e : C b=r.cell
      · simp [dest,e]
      · simp only [dest,if_neg e];exact (geometry M pos exh _).cost _ r.feasible
    have h := sum_le_sum (s:=Finset.univ) (fun b _ => mul_le_mul_of_nonneg_left (cap b) (qp b))
    simpa only [zero_add,←sum_mul,norm m,one_mul] using h

noncomputable def move (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U)) (r : Row M) (a : Q) : Move M r a := by
  classical
  by_cases k : known M r.cell
  · exact Classical.choice (passive M pos exh r a (Or.inl k))
  · by_cases s : ∀b,(child M r.cell a b).card<r.cell.card
    · exact Classical.choice (active M pos r k ⟨a,s⟩)
    · exact Classical.choice (passive M pos exh r a (Or.inr s))

#print axioms move
end QueryDiscount.EntropyDispatch
