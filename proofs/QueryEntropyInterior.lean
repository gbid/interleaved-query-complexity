import QueryEntropyRealization
import QueryReliability

namespace QueryDiscount.EntropyInterior
open Finset Cert GridRecursion EntropyFlow EntropyRealization
open scoped BigOperators
variable {X Q Z R : Type} [Fintype Q] [Fintype Z] [Fintype R] {M : Model X Q Z}

/-- Two feasible points on the same physical history table can be mixed in reach coordinates. -/
noncomputable def addFlows (D E : Flow M R) (cells : E.cell=D.cell) (steps : E.step=D.step)
    (u v : ℝ) (up : 0<u) (vp : 0<v) : Flow M R where
  cell := D.cell
  step := D.step
  part := D.part
  reach r := u*D.reach r+v*E.reach r
  cost r := u*D.cost r+v*E.cost r
  work r := u*D.work r+v*E.work r
  rp r := add_nonneg (mul_nonneg up.le (D.rp _)) (mul_nonneg vp.le (E.rp _))
  cp r := add_nonneg (mul_nonneg up.le (D.cp _)) (mul_nonneg vp.le (E.cp _))
  dead r h := by
    have d : D.reach r=0 := by
      by_contra x
      have := mul_pos up (lt_of_le_of_ne (D.rp _) (Ne.symm x))
      linarith [mul_nonneg vp.le (E.rp r)]
    have e : E.reach r=0 := by simpa [d,vp.ne'] using h
    simp [D.dead _ d,E.dead _ e]
  settled r h := by simp [D.settled _ h,E.settled _ (cells ▸ h)]
  rows r a := by
    rw [sum_add_distrib,←mul_sum,←mul_sum,D.rows,←steps,E.rows]
  support r a y h := by
    by_cases d : 0<D.reach (D.step r a y)
    · exact D.support _ _ _ d
    · have zero := le_antisymm (le_of_not_gt d) (D.rp _)
      have e : 0<E.reach (E.step r a y) := by rw [steps]; simpa [zero,vp] using h
      simpa [cells,steps] using E.support _ _ _ e
  guarantee r a := by
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    have he := mul_le_mul_of_nonneg_left (E.guarantee r a) vp.le
    rw [steps] at he
    linarith [mul_le_mul_of_nonneg_left (D.guarantee r a) up.le]
  budget r a := by
    let p (y : Bool) := localMass M (D.cell (D.step r a y))/localMass M (D.cell r)
    have de (y : Bool) : D.reach (D.step r a y)≤D.reach r :=
      (single_le_sum (s:=univ) (fun b _ => D.rp (D.step r a b)) (mem_univ y)).trans_eq (D.rows r a)
    have ee (y : Bool) : E.reach (D.step r a y)≤E.reach r := by
      rw [←steps]
      exact (single_le_sum (s:=univ) (fun b _ => E.rp (E.step r a b)) (mem_univ y)).trans_eq (E.rows r a)
    have h := sum_le_sum (s:=univ) (fun (y : Bool) _ =>
      show term (p y) (u*D.reach r+v*E.reach r) (u*D.reach (D.step r a y)+v*E.reach (D.step r a y))
          +(u*D.cost (D.step r a y)+v*E.cost (D.step r a y)) ≤
        u*(term (p y) (D.reach r) (D.reach (D.step r a y))+D.cost (D.step r a y))
          +v*(term (p y) (E.reach r) (E.reach (D.step r a y))+E.cost (D.step r a y)) by
        linarith [joint_convex (p:=p y) up.le vp.le (D.rp r) (E.rp r) (D.rp _) (de y) (E.rp _) (ee y)])
    apply h.trans
    rw [sum_add_distrib,←mul_sum,←mul_sum]
    have e := E.budget r a
    rw [cells,steps] at e
    exact add_le_add (mul_le_mul_of_nonneg_left (D.budget r a) up.le) (mul_le_mul_of_nonneg_left e vp.le)

/-- The work constraint may be tight at the optimizing flow. Only some feasible
point on this physical table must have strictly larger work. -/
theorem operational [Fintype X] [Nonempty Z] (D E : Flow M R) (cells : E.cell=D.cell) (steps : E.step=D.step)
    (r : R) (root : D.cell r=univ) (dr : D.reach r=1) (er : E.reach r=1)
    (pn : ∑x,M.mass x=1) (π : ℝ) (pp : 0≤π) (floor : ∀x,π≤M.mass x) {t κ : ℝ} (tp : 0≤t)
    (w : t≤D.work r) (k : D.cost r<κ) (interior : t<E.work r) :
    ∃N : ℕ,∀n≥N,∀b : ℕ,(b:ℝ)≤t*n → ∀T : Tree (Fin n×Q) (Fin n→Z),
      (∀x,T.depth (copies M (Fin n)).test x≤b) →
      (π/2)*Real.exp (-κ*n)≤1-successMass (copies M (Fin n)) (blocks univ n) T := by
  let v := min (1/2:ℝ) ((κ-D.cost r)/(2*(E.cost r+1)))
  have den : 0<2*(E.cost r+1) := by linarith [E.cp r]
  have vp : 0<v := lt_min (by norm_num) (div_pos (sub_pos.mpr k) den)
  have vs : v≤1/2 := min_le_left .. 
  have up : 0<1-v := by linarith
  have sm := (le_div_iff₀ den).mp (min_le_right (1/2:ℝ) ((κ-D.cost r)/(2*(E.cost r+1))))
  change v*(2*(E.cost r+1))≤κ-D.cost r at sm
  let F := addFlows D E cells steps (1-v) v up vp
  apply EntropyRealization.operational F r root (by change (1-v)*D.reach r+v*E.reach r=1;rw [dr,er];ring) pn π pp floor tp
  · change t<(1-v)*D.work r+v*E.work r
    nlinarith [mul_le_mul_of_nonneg_left w up.le,mul_lt_mul_of_pos_left interior vp]
  · change (1-v)*D.cost r+v*E.cost r<κ
    nlinarith [mul_nonneg vp.le (D.cp r),mul_nonneg vp.le (E.cp r)]

def costs (E : Flow M R) (r : R) (t : ℝ) : Set ℝ :=
  {c | ∃D : Flow M R,D.cell=E.cell ∧ D.step=E.step ∧ D.reach r=1 ∧ t≤D.work r ∧ D.cost r=c}

/-- The value of the physical one-row entropy program bounds every capped decoder. -/
theorem program [Fintype X] [Nonempty Z] (E : Flow M R) (r : R) (root : E.cell r=univ) (one : E.reach r=1)
    (pn : ∑x,M.mass x=1) (π : ℝ) (pp : 0≤π) (floor : ∀x,π≤M.mass x) {t κ : ℝ} (tp : 0≤t)
    (interior : t<E.work r) (above : sInf (costs E r t)<κ) :
    ∃N : ℕ,∀n≥N,∀b : ℕ,(b:ℝ)≤t*n → ∀T : Tree (Fin n×Q) (Fin n→Z),
      (∀x,T.depth (copies M (Fin n)).test x≤b) →
      (π/2)*Real.exp (-κ*n)≤1-successMass (copies M (Fin n)) (blocks univ n) T := by
  have ne : (costs E r t).Nonempty := ⟨E.cost r,E,rfl,rfl,one,interior.le,rfl⟩
  obtain ⟨c,⟨D,cells,steps,dr,w,dc⟩,k⟩ := exists_lt_of_csInf_lt ne above
  exact operational D E cells.symm steps.symm r (by rw [cells,root]) dr one pn π pp floor tp w (dc ▸ k) interior

open Filter
open scoped Topology

/-- The actual optimal failure exponent is bounded by the infimum of a
single-row physical entropy cone program with weak work constraint. -/
theorem exponent [Fintype X] [Nonempty X] [Nonempty Z] (E : Flow M R) (r : R)
    (root : E.cell r=univ) (one : E.reach r=1) (pn : ∑x,M.mass x=1)
    (π : ℝ) (pp : 0<π) (floor : ∀x,π≤M.mass x) {t : ℝ} (tp : 0≤t) (interior : t<E.work r) :
    (Tendsto (fun n : ℕ => -Real.log (1-bestSuccess M t n)/n) atTop (𝓝 (rate M t))) ∧
      rate M t≤sInf (costs E r t) := by
  let I := sInf (costs E r t)
  have tail (κ : ℝ) (ok : I<κ) : ∀ᶠ n : ℕ in atTop,(π/2)*Real.exp (-κ*n)≤1-bestSuccess M t n := by
    obtain ⟨N,h⟩ := program E r root one pn π pp.le floor tp interior ok
    filter_upwards [eventually_ge_atTop N] with n hn
    have cap : bestSuccess M t n≤1-(π/2)*Real.exp (-κ*n) := by
      apply csSup_le (achieved_nonempty M (Classical.choice ‹Nonempty Z›) tp n)
      rintro u ⟨T,fit,rfl⟩
      have z := h n hn ⌊t*n⌋₊ (Nat.floor_le (mul_nonneg tp (Nat.cast_nonneg _))) T (fun x => Nat.le_floor (fit x))
      linarith
    linarith
  rcases all_budgets M (fun x => pp.trans_le (floor x)) pn tp with ⟨_,sure⟩ | ⟨_,lim⟩
  · obtain ⟨n,h⟩ := (tail (I+1) (by linarith)).exists
    rw [sure,sub_self] at h
    exact False.elim ((not_lt_of_ge h) (by positivity))
  · refine ⟨lim,?_⟩
    by_contra! no
    let κ := (rate M t+I)/2
    have above : I<κ := by dsimp [κ,I] at *;linarith
    have bound : rate M t≤κ := by
      have upper := (tendsto_const_div_atTop_nhds_zero_nat (-Real.log (π/2))).add_const κ
      rw [zero_add] at upper
      apply le_of_tendsto_of_tendsto lim upper
      filter_upwards [tail κ above,eventually_gt_atTop 0] with n h hn
      have lp : 0<π/2 := by positivity
      have cmp := Real.log_le_log (mul_pos lp (Real.exp_pos _)) h
      rw [Real.log_mul lp.ne' (Real.exp_ne_zero _),Real.log_exp] at cmp
      have np : 0<(n:ℝ) := by exact_mod_cast hn
      apply (div_le_iff₀ np).mpr
      rw [add_mul,div_mul_cancel₀ _ np.ne']
      linarith
    dsimp [κ,I] at bound;linarith

#print axioms operational
#print axioms program
#print axioms exponent
end QueryDiscount.EntropyInterior
