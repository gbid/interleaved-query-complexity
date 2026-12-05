import QueryEntropyRaw
import QueryEntropyTree

namespace QueryDiscount.EntropyUnfold
open Finset Set Cert GridRecursion EntropyActions EntropyRaw EntropyTree
open scoped BigOperators
variable {X Q Z : Type} [Fintype Q] [Fintype Z] (M : Model X Q Z)

/-- A finite extensive-form one-row program, with an explicit tolerance for arbitrary
orderings of the legal probes at each history. -/
inductive Represents : Finset X→Game→Prop where
  | leaf {U : Finset X} : known M U → Represents U .done
  | ask {U : Finset X} (z : ¬known M U) (n : ℕ) (e : Fin (n+1)≃Action M U)
      (g : Fin (n+1)→Bool→Game)
      (kids : ∀i b,Represents (child M U (e i).val b) (g i b)) :
      Represents U (.node n (fun i => nom M U (e i)) g)

theorem construct (exh : ∀U,¬known M U → Nonempty (Action M U)) (U : Finset X) :
    ∃G,Represents M U G := by
  induction U using (measure (fun U : Finset X => U.card)).wf.induction with
  | h U ih =>
    classical
    by_cases z : known M U
    · exact ⟨_,.leaf z⟩
    · let _ := exh U z
      obtain ⟨n,card⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_ne_zero (α:=Action M U))
      let e : Fin (n+1) ≃ Action M U := (finCongr card.symm).trans (Fintype.equivFin _).symm
      have children (i : Fin (n+1)) (b) := ih _ ((e i).property b)
      choose g rep using children
      exact ⟨_,.ask z n e g rep⟩

theorem nominal (pos : ∀x,0<M.mass x) {U G} (H : Represents M U G) : Nominal G := by
  induction H with
  | leaf => trivial
  | ask z n e g kids ih =>
    exact fun i => ⟨(EntropyActions.nominal M pos (e i)).1,(EntropyActions.nominal M pos (e i)).2,ih i⟩

theorem clamp (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U)) {U} {p : Point}
    (h : p∈body M U) : (max p.1 0,p.2)∈body M U := by
  rcases le_total p.1 0 with low|high
  · rw [max_eq_right low]
    obtain ⟨z,hz,w,c⟩ := (geometry M pos exh U).origin
    exact ⟨z,hz,w,c.trans ((geometry M pos exh U).cost p h)⟩
  · rw [max_eq_left high];exact h

theorem robust (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    {U G} (H : Represents M U G) : ∀w c,Robust G w c ↔ 0≤w ∧ (w,c)∈body M U := by
  induction H with
  | leaf z =>
    intro w c;rw [stopped M z]
    change (w=0 ∧ 0≤c) ↔ 0≤w ∧ w≤0 ∧ 0≤c
    constructor
    · rintro ⟨rfl,h⟩;exact ⟨le_rfl,le_rfl,h⟩
    · rintro ⟨h,k,l⟩;exact ⟨le_antisymm k h,l⟩
  | @ask U z n e g kids ih =>
    let _ := exh U z
    intro w c
    constructor
    · rintro ⟨wp,cp,actions⟩
      refine ⟨wp,(live M pos z _).mpr ?_⟩
      intro a
      obtain ⟨i,rfl⟩ := e.surjective a
      obtain ⟨q,v,k,qp,qn,sub,wk,ent⟩ := actions i
      let p (b : Bool) : Point := if 0<q b then (v b,k b) else (0,0)
      have inside (b) : p b∈body M (child M U (e i).val b) := by
        by_cases f : 0<q b
        · simpa only [p,if_pos f] using ((ih i b _ _).mp (sub b f)).2
        · simpa only [p,if_neg f] using (geometry M pos exh _).origin
      have eqW (b) : q b*(p b).1=q b*v b := by
        by_cases f : 0<q b
        · simp [p,f]
        · have zz := le_antisymm (le_of_not_gt f) (qp b);simp [zz]
      have eqC (b) : q b*(Real.log (q b/nom M U (e i) b)+(p b).2)=q b*(Real.log (q b/nom M U (e i) b)+k b) := by
        by_cases f : 0<q b
        · simp [p,f]
        · have zz := le_antisymm (le_of_not_gt f) (qp b);simp [zz]
      refine ⟨q,qp,qn,p,inside,?_,?_⟩
      · simpa only [eqW] using (show w≤1+∑b,q b*v b from wk)
      · simpa only [eqC] using ent
    · rintro ⟨wp,h⟩
      refine ⟨wp,(geometry M pos exh U).cost _ h,fun i => ?_⟩
      obtain ⟨q,qp,qn,v,hv,wk,ent⟩ := (live M pos z _).mp h (e i)
      refine ⟨q,fun b => max (v b).1 0,fun b => (v b).2,qp,qn,fun b _ => (ih i b _ _).mpr
        ⟨le_max_right ..,clamp M pos exh (hv b)⟩,?_,ent⟩
      exact wk.trans (add_le_add_right (sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (le_max_left ..) (qp b))) 1)

theorem flow (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    {U G} (H : Represents M U G) {t : ℝ} (tp : 0≤t) (c : ℝ) :
    Flow G 1 t c ↔ (t,c)∈body M U := by
  rw [←root_equivalence G (nominal M pos H),robust M pos exh H];simp [tp]

#print axioms construct
#print axioms flow
end QueryDiscount.EntropyUnfold
