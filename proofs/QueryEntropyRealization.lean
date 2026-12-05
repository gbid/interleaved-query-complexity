import QueryEntropyRate
import QueryEntropyFlow
namespace QueryDiscount.EntropyRealization
open Finset Cert GridRecursion EntropyFlow EntropyPhysical
open scoped BigOperators
variable {X Q Z R : Type} [Fintype Q] [Fintype Z] [Fintype R]

/-- Linear reach and work constraints and relative-entropy perspective
constraints on an unfolded finite table of physical one-row histories. -/
structure Flow (M : Model X Q Z) (R : Type) where
  cell : R→Finset X
  step : R→Q→Bool→R
  part : ∀r a y,cell (step r a y)=child M (cell r) a y
  reach : R→ℝ
  work : R→ℝ
  cost : R→ℝ
  rp : ∀r,0≤reach r
  cp : ∀r,0≤cost r
  dead : ∀r,reach r=0 → work r=0
  settled : ∀r,known M (cell r) → work r=0
  rows : ∀r a,∑y,reach (step r a y)=reach r
  support : ∀r a y,0<reach (step r a y) → 0<localMass M (cell (step r a y))
  guarantee : ∀r a,work r≤reach r+∑y,work (step r a y)
  budget : ∀r a,(∑y,(term (localMass M (cell (step r a y))/localMass M (cell r))
    (reach r) (reach (step r a y)) + cost (step r a y)))≤cost r

variable {M : Model X Q Z}
noncomputable def nom (D : Flow M R) (r : R) (a : Q) (y : Bool) :=
  localMass M (D.cell (D.step r a y))/localMass M (D.cell r)
noncomputable def prob (D : Flow M R) (r : R) (a : Q) (y : Bool) :=
  if D.reach r=0 then nom D r a y else D.reach (D.step r a y)/D.reach r
noncomputable def like (D : Flow M R) (r : R) (a : Q) (y : Bool) :=
  Real.log (prob D r a y/nom D r a y)

theorem nom_norm (D : Flow M R) (r) (live : 0<localMass M (D.cell r)) (a) :
    (∑y,nom D r a y)=1 := by
  simp only [nom,Fintype.sum_bool,←add_div,D.part,mass_partition,div_self live.ne']

theorem norm (D : Flow M R) (r) (live : 0<localMass M (D.cell r)) (a) :
    (∑y,prob D r a y)=1 := by
  by_cases zero : D.reach r=0
  · simpa [prob,zero] using nom_norm D r live a
  · simp only [prob,if_neg zero,←sum_div,D.rows,div_self zero]

theorem collapsed (D : Flow M R) (r) (zero : D.reach r=0) (a y) :
    D.reach (D.step r a y)=0 := by
  apply le_antisymm _ (D.rp _)
  rw [←zero,←D.rows r a]
  exact single_le_sum (fun i _ => D.rp _) (mem_univ y)

theorem erased (D : Flow M R) (r) (zero : D.reach r=0) (a y) :
    like D r a y=0 := by
  simp only [like,prob,zero,if_pos]
  by_cases emp : nom D r a y=0 <;> simp [emp]

theorem dom (D : Flow M R) (r) (live : 0<localMass M (D.cell r)) (a y) :
    localMass M (D.cell r)*(prob D r a y*Real.exp (-(like D r a y))) ≤ localMass M (D.cell (D.step r a y)) := by
  have pm : 0≤localMass M (D.cell (D.step r a y)) := sum_nonneg (fun x _ => M.nonneg x)
  by_cases zero : D.reach r=0
  · simp only [prob,zero,if_pos,erased D r zero,neg_zero,Real.exp_zero,mul_one,nom]
    exact (by field_simp [live.ne'] : localMass M (D.cell r)*(localMass M (D.cell (D.step r a y))/localMass M (D.cell r))=localMass M (D.cell (D.step r a y))).le
  by_cases no : D.reach (D.step r a y)=0
  · simp [prob,zero,no,pm]
  have np : 0<nom D r a y := div_pos (D.support r a y (lt_of_le_of_ne (D.rp _) (Ne.symm no))) live
  have qp : 0<prob D r a y := by simpa [prob,zero] using div_pos (lt_of_le_of_ne (D.rp _) (Ne.symm no)) (lt_of_le_of_ne (D.rp _) (Ne.symm zero))
  rw [like,Real.exp_neg,Real.exp_log (div_pos qp np),inv_div,←mul_assoc]
  unfold nom
  field_simp [live.ne',qp.ne'] <;> first | exact le_rfl | ring

theorem terms (D : Flow M R) (r) (live : 0<localMass M (D.cell r)) (pos : 0<D.reach r) (a y) :
    D.reach r*(prob D r a y*(like D r a y+D.cost (D.step r a y)/D.reach (D.step r a y))) ≤
      term (nom D r a y) (D.reach r) (D.reach (D.step r a y))+D.cost (D.step r a y) := by
  let c := D.step r a y
  change _ ≤ term _ _ (D.reach c)+D.cost c
  have pj : prob D r a y=D.reach c/D.reach r := by simp [prob,pos.ne',c]
  by_cases z : D.reach c=0
  · simp [pj,z,term,D.cp]
  · have np : 0<nom D r a y := div_pos (D.support r a y (lt_of_le_of_ne (D.rp _) (Ne.symm z))) live
    have rq : D.reach r*prob D r a y=D.reach c := by rw [pj];field_simp
    have rep := normalized pos np (div_nonneg (D.rp c) pos.le)
    rw [show D.reach r*(D.reach c/D.reach r)=D.reach c by field_simp] at rep
    rw [rep,←pj]
    change D.reach r*(prob D r a y*(like D r a y+D.cost c/D.reach c))≤D.reach r*(prob D r a y*like D r a y)+D.cost c
    rw [mul_add,mul_add,←mul_assoc (D.reach r) (prob D r a y) (D.cost c/D.reach c),rq]
    rw [show D.reach c*(D.cost c/D.reach c)=D.cost c by field_simp]

noncomputable def toCertificate (D : Flow M R) : Certificate M R where
  cell := D.cell
  child := D.step
  W r := D.work r/D.reach r
  K r := D.cost r/D.reach r
  q := prob D
  h := like D
  box := D.part
  entropy_nonneg r := div_nonneg (D.cp r) (D.rp r)
  settled r known := by simp [D.settled r known]
  response_nonneg r a y := by
    unfold prob nom
    split
    · exact div_nonneg (sum_nonneg (fun x _ => M.nonneg x)) (sum_nonneg (fun x _ => M.nonneg x))
    · exact div_nonneg (D.rp _) (D.rp _)
  norm := norm D
  domination := dom D
  work r live a := by
    have n := norm D r live a
    by_cases zero : D.reach r=0
    · simp [zero,collapsed D r zero,←sum_neg_distrib];simp only [Fintype.sum_bool] at n;linarith
    · have pos := lt_of_le_of_ne (D.rp r) (Ne.symm zero)
      have prod (y) : D.reach r*(prob D r a y*(D.work (D.step r a y)/D.reach (D.step r a y)))=D.work (D.step r a y) := by
        by_cases no : D.reach (D.step r a y)=0
        · simp [prob,zero,no,D.dead _ no]
        · simp [prob,zero];field_simp
      have hw : D.work r/D.reach r ≤ 1+∑y,prob D r a y*(D.work (D.step r a y)/D.reach (D.step r a y)) := by
        apply (div_le_iff₀ pos).mpr
        rw [mul_comm,mul_add,mul_one,mul_sum];simp_rw [prod];exact D.guarantee r a
      simp only [mul_neg,mul_add,mul_sub,mul_one,sum_neg_distrib,sum_add_distrib,sum_sub_distrib,←sum_mul,n,one_mul]
      linarith
  entropy r live a := by
    have n := norm D r live a
    by_cases zero : D.reach r=0
    · simp [zero,collapsed D r zero,erased D r zero]
    · have pos := lt_of_le_of_ne (D.rp r) (Ne.symm zero)
      have hw : (∑y,prob D r a y*(like D r a y+D.cost (D.step r a y)/D.reach (D.step r a y)))≤D.cost r/D.reach r := by
        apply (le_div_iff₀ pos).mpr;rw [mul_comm,mul_sum]
        exact (sum_le_sum (fun y _ => terms D r live pos a y)).trans (D.budget r a)
      simp only [mul_sub,sum_sub_distrib,←sum_mul,n,one_mul];linarith

theorem operational [Fintype X] [Nonempty Z] (D : Flow M R) (r : R) (root : D.cell r=univ) (one : D.reach r=1)
    (pn : ∑x,M.mass x=1) (π : ℝ) (pp : 0≤π) (floor : ∀x,π≤M.mass x) {t κ : ℝ} (tp : 0≤t)
    (w : t<D.work r) (k : D.cost r<κ) :
    ∃N : ℕ,∀n≥N,∀b : ℕ,(b:ℝ)≤t*n → ∀T : Tree (Fin n×Q) (Fin n→Z),
      (∀x,T.depth (copies M (Fin n)).test x≤b) →
      (π/2)*Real.exp (-κ*n)≤1-successMass (copies M (Fin n)) (blocks univ n) T :=
  EntropyRate.eventual M (toCertificate D) r root pn π pp floor tp (by simpa [toCertificate,one] using w)
    (by simpa [toCertificate,one] using k)

#print axioms operational
end QueryDiscount.EntropyRealization
