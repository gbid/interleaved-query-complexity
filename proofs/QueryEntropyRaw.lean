import QueryEntropyGridRate
import QueryEntropyCore
import QueryEntropyConvexAction

namespace QueryDiscount.EntropyRaw
open Finset Set Cert GridRecursion EntropyActions EntropyCore EntropyGridLimit
open scoped BigOperators
variable {X Q Z : Type} [Fintype Q] [Fintype Z]
open Classical in
noncomputable def core (M : Model X Q Z) : Finset X→Set Point :=
  (measure (fun U : Finset X => U.card)).wf.fix (fun U rec =>
    if known M U then {(0,0)} else if live : Nonempty (Action M U) then
      together (fun a : Action M U => EntropyCore.next (nom M U a) (fun b => rec (child M U a.val b) (a.property b)))
    else {(0,0)})

def body (M : Model X Q Z) (U : Finset X) := dom (core M U)

theorem stop_core (M : Model X Q Z) {U : Finset X} (z : known M U) : core M U={(0,0)} := by
  classical
  unfold core;rw [WellFounded.fix_eq];simp [z]
theorem live_core (M : Model X Q Z) {U : Finset X} (z : ¬known M U) [Nonempty (Action M U)] :
    core M U=together (fun a : Action M U => EntropyCore.next (nom M U a) (fun b => core M (child M U a.val b))) := by
  classical
  unfold core;rw [WellFounded.fix_eq];simp [z,show Nonempty (Action M U) from inferInstance]

theorem stopped (M : Model X Q Z) {U : Finset X} (z : known M U) (p : Point) :
    p∈body M U ↔ p.1≤0 ∧ 0≤p.2 := by simp [body,stop_core M z,dom]

theorem live (M : Model X Q Z) (pos : ∀x,0<M.mass x) {U : Finset X} (z : ¬known M U)
    [Nonempty (Action M U)] (p : Point) : p∈body M U ↔ ∀a,p∈Forced M (body M) U a := by
  rw [body,live_core M z,common]
  apply forall_congr';intro a
  rw [action M pos a (body M) (fun b => core M (child M U a.val b)) (fun _ => rfl)]

structure Geometry (M : Model X Q Z) (U : Finset X) : Prop where
  compact : IsCompact (core M U)
  origin : (0,0)∈body M U
  cost : ∀p∈body M U,0≤p.2
  convex : Convex ℝ (body M U)

theorem geometry (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (U : Finset X) : Geometry M U := by
  induction U using (measure (fun U : Finset X => U.card)).wf.induction with
  | h U ih =>
    classical
    by_cases z : known M U
    · have eq : body M U=Set.Iic (0:ℝ) ×ˢ Set.Ici (0:ℝ) := Set.ext (stopped M z)
      refine ⟨stop_core M z ▸ isCompact_singleton,(stopped M z _).mpr ⟨le_rfl,le_rfl⟩,
        fun p hp => ((stopped M z p).mp hp).2,?_⟩
      rw [eq];exact (convex_Iic _).prod (convex_Ici _)
    · let _ := exh U z
      have g (a : Action M U) (b : Bool) := ih _ (a.property b)
      have eq := live M pos z
      refine ⟨?_,(eq _).mpr (fun a => axes M pos _ a (fun b => (g a b).origin) le_rfl le_rfl),?_,?_⟩
      · rw [live_core M z];exact compact_together (fun a => compact_next _ (fun b => (g a b).compact))
      · intro p hp
        let a := Classical.choice (exh U z)
        exact EntropyActions.cost M pos _ a (fun b => (g a b).cost) ((eq _).mp hp a)
      · intro x hx y hy a b ap bp ab
        apply (eq _).mpr;intro i
        exact EntropyConvexAction.convex M pos i _ (fun v => (g i v).convex)
          ((eq _).mp hx i) ((eq _).mp hy i) ap bp ab

theorem maximal (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (U : Finset X) (s : ℝ) (sp : 0≤s) :
    ∃p∈body M U,∀q∈body M U,q.1*s-q.2≤p.1*s-p.2 := by
  have g := geometry M pos exh U
  obtain ⟨v,hv,_⟩ := g.origin
  obtain ⟨p,hp,ub⟩ := g.compact.exists_isMaxOn (show (core M U).Nonempty from ⟨v,hv⟩)
    (show ContinuousOn (fun p : Point => p.1*s-p.2) (core M U) from (by fun_prop : Continuous _).continuousOn)
  refine ⟨p,⟨p,hp,le_rfl,le_rfl⟩,?_⟩
  rintro q ⟨a,ha,w,c⟩
  exact (sub_le_sub (mul_le_mul_of_nonneg_right w sp) c).trans (ub ha)

noncomputable def support (M : Model X Q Z) (U : Finset X) (s : ℝ) :=
  sSup ((fun p : Point => p.1*s-p.2) '' (body M U))

theorem supports (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (U : Finset X) (s : ℝ) (sp : 0≤s) :
    (∀q∈body M U,q.1*s-q.2≤support M U s) ∧ ∃p∈body M U,p.1*s-p.2=support M U s := by
  obtain ⟨p,hp,ub⟩ := maximal M pos exh U s sp
  have eq : support M U s=p.1*s-p.2 :=
    le_antisymm (csSup_le ⟨_,p,hp,rfl⟩ (fun _ ⟨q,hq,eq⟩ => by subst_vars;exact ub q hq))
      (le_csSup ⟨_,fun _ ⟨q,hq,eq⟩ => by subst_vars;exact ub q hq⟩ ⟨p,hp,rfl⟩)
  rw [eq];exact ⟨ub,p,hp,rfl⟩

noncomputable def regions (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U)) : Regions M where
  S := body M
  ψ := support M
  origin U := (geometry M pos exh U).origin
  cost U := (geometry M pos exh U).cost
  terminal U z x xp := by
    obtain ⟨p,hp,h⟩ := (supports M pos exh U x xp).2
    have low := (supports M pos exh U x xp).1 (0,0) (geometry M pos exh U).origin
    have cond := (stopped M z p).mp hp
    change 0*x-0≤support M U x at low
    nlinarith [mul_nonpos_of_nonpos_of_nonneg cond.1 xp,cond.2]
  join U z p h := @Iff.mpr _ _ (@live _ _ _ _ _ M pos U z (exh U z) p) h
  convex U a := EntropyConvexAction.convex M pos a _ (fun b => (geometry M pos exh _).convex)
  closed U a := by
    rw [←action M pos _ _ (fun b => core M (child M U a.val b)) (fun _ => rfl)]
    exact closed (compact_next _ (fun b => (geometry M pos exh _).compact))
  bound U x xp := (supports M pos exh U x xp).1
  attained U x xp := (supports M pos exh U x xp).2

#print axioms geometry
#print axioms regions
end QueryDiscount.EntropyRaw
