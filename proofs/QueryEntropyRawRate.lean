import QueryEntropyDispatch

namespace QueryDiscount.EntropyRawRate
open Finset Filter Cert GridRecursion EntropyActions EntropyRaw EntropyDispatch EntropyPhysical EntropyRate EntropyReach
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z]

theorem physical (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (pn : ∑x,M.mass x=1) (π : ℝ) (pp : 0≤π) (floor : ∀x,π≤M.mass x) (p : Point) (hp : p∈body M univ)
    {t κ : ℝ} (tp : 0≤t) (w : t<p.1) (k : p.2<κ) :
    ∃N : ℕ,∀n≥N,∀b : ℕ,(b:ℝ)≤t*n → ∀T : Tree (Fin n×Q) (Fin n→Z),
      (∀x,T.depth (copies M (Fin n)).test x≤b) →
      (π/2)*Real.exp (-κ*n)≤1-successMass (copies M (Fin n)) (blocks univ n) T := by
  classical
  let root : Row M := ⟨univ,p,hp⟩
  let act (r : Row M) (d : Q×Bool) := (move M pos exh r d.1).toRow d.2
  obtain ⟨S,has,closed⟩ := enclosure (fun r : Row M => r.cell.card) act
    (fun r d => (move M pos exh r d.1).smaller d.2) root
  let R := {r : Row M // r∈S}
  let child (r : R) (a : Q) (b : Bool) : R := ⟨act r.val (a,b),closed _ r.property (a,b)⟩
  let C : Certificate M R := {
    cell := fun r => r.val.cell
    child := child
    W := fun r => work M r.val
    K := fun r => r.val.val.2
    q := fun r a => (move M pos exh r.val a).prob
    h := fun r a => (move M pos exh r.val a).logD
    box := fun r a b => (move M pos exh r.val a).box b
    entropy_nonneg := fun r => (geometry M pos exh _).cost _ r.val.feasible
    settled := fun r h => max_eq_right ((stopped M h _).mp r.val.feasible).1
    response_nonneg := fun r a b => (move M pos exh r.val a).nn b
    norm := fun r h a => (move M pos exh r.val a).norm h
    domination := fun r h a b => (move M pos exh r.val a).mass h b
    work := by
      intro r h a
      let m := move M pos exh r.val a
      have g := m.workDrift h
      have N := m.norm h
      change (∑b,m.prob b*(-(work M (m.toRow b)-work M r.val+1)))≤0
      simp only [neg_add_rev,neg_sub,mul_sub,mul_add,sum_add_distrib,sum_sub_distrib,←sum_mul,N,one_mul,mul_neg,mul_one,sum_neg_distrib]
      linarith
    entropy := by
      intro r h a
      let m := move M pos exh r.val a
      have g := m.entDrift h
      have N := m.norm h
      change (∑b,m.prob b*(m.logD b+(m.toRow b).val.2-r.val.val.2))≤0
      simp only [mul_sub,sum_sub_distrib,←sum_mul,N,one_mul];linarith }
  let r : R := ⟨root,has⟩
  exact EntropyRate.eventual M C r rfl pn π pp floor tp (w.trans_le (le_max_left ..)) k

noncomputable def value (M : Model X Q Z) (t : ℝ) := sInf {c : ℝ | (t,c)∈body M univ}

theorem near (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (t κ : ℝ) (room : ∃p∈body M univ,t<p.1) (above : value M t<κ) :
    ∃p∈body M univ,t<p.1 ∧ p.2<κ := by
  obtain ⟨e,he,ew⟩ := room
  have tight : (t,e.2)∈body M univ := by
    obtain ⟨a,ha,aw,ak⟩ := he
    exact ⟨a,ha,ew.le.trans aw,ak⟩
  obtain ⟨c,hc,ck⟩ := exists_lt_of_csInf_lt (s:={c : ℝ | (t,c)∈body M univ}) ⟨e.2,tight⟩ above
  change (t,c)∈body M univ at hc
  let b := min (1/2:ℝ) ((κ-c)/(2*(e.2+1)))
  have ek := (geometry M pos exh _).cost _ he
  have cp := (geometry M pos exh _).cost _ hc
  change 0≤c at cp
  have den : 0<2*(e.2+1) := by linarith
  have bp : 0<b := lt_min (by norm_num) (div_pos (sub_pos.mpr ck) den)
  have vs : b≤1/2 := min_le_left ..
  have ap : 0≤1-b := by linarith
  have bd := (le_div_iff₀ den).mp (min_le_right (1/2:ℝ) ((κ-c)/(2*(e.2+1))))
  change b*(2*(e.2+1))≤κ-c at bd
  refine ⟨_,(geometry M pos exh _).convex hc he ap bp.le (by ring),?_,?_⟩
  · change t<(1-b)*t+b*e.1
    nlinarith [mul_lt_mul_of_pos_left ew bp]
  · change (1-b)*c+b*e.2<κ
    nlinarith [mul_nonneg bp.le cp,mul_nonneg bp.le ek]

#print axioms physical
#print axioms near
end QueryDiscount.EntropyRawRate
