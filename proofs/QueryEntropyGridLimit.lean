import QueryEntropyActions

namespace QueryDiscount.EntropyGridLimit
open Finset Filter Set Cert GridSupport GridGeometry GridRecursion GridCompact GridLines GridObstacles EntropyActions
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype Q] [Fintype Z]

/-- Geometric properties of the stopped one-row work/entropy epigraph. Forced
epigraphs below use the literal conditional-work and conditional-KL inequalities. -/
structure Regions (M : Model X Q Z) where
  S : Finset X→Set Point
  ψ : Finset X→ℝ→ℝ
  origin : ∀U,(0,0)∈S U
  cost : ∀U,∀p∈S U,0≤p.2
  terminal : ∀U,known M U → ∀x,0≤x → ψ U x=0
  join : ∀U,¬known M U → ∀p,(∀a : Action M U,p∈Forced M S U a) → p∈S U
  convex : ∀U,∀a : Action M U,Convex ℝ (Forced M S U a)
  closed : ∀U,∀a : Action M U,IsClosed (Forced M S U a)
  bound : ∀U x,0≤x → ∀p∈S U,p.1*x-p.2≤ψ U x
  attained : ∀U x,0≤x → ∃p∈S U,p.1*x-p.2=ψ U x

theorem upper (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (D : Regions M) (U : Finset X) : ∀s,0≤s → Upper (fun n => sample M U n s) (D.ψ U s) := by
  induction U using (measure (fun U : Finset X => U.card)).wf.induction with
  | h U ih =>
    classical
    intro s sp
    by_cases term : known M U
    · intro z hz
      rw [D.terminal U term s sp] at hz
      apply Eventually.of_forall;intro n
      simp only [sample,profile_eq M _ _ U,step,if_pos term];exact hz
    · obtain ⟨P,pB,pExact,pAll⟩ := lines M pos exh U sp
      let F (a : Action M U) (x : ℝ) := x+moment M U a (fun b => D.ψ (child M U a.val b) x)
      have recov (p : Point) (test : ∀a x,0≤x → p.1*x-p.2≤F a x) : p∈D.S U := by
        apply D.join U term p
        intro a
        by_contra no
        have ax {w c : ℝ} (wl : w≤0) (cp : 0≤c) := axes M pos D.S a (fun b => D.origin _) wl cp
        obtain ⟨x,xp,z,cap,strict⟩ := EntropySeparation.separate _ (D.convex U a) (D.closed U a)
          (ax le_rfl le_rfl) (fun u hu => ax (neg_nonpos.mpr hu) le_rfl) (fun _ hu => ax le_rfl hu)
          (fun q hq => EntropyActions.cost M pos _ a (fun b => D.cost _) hq) p.1 p.2 no
        obtain ⟨q,hq,eq⟩ := gibbs M pos D.S a x _ (fun b => D.attained (child M U a.val b) x xp)
        have h := test a x xp
        change p.1*x-p.2 ≤ x+moment M U a _ at h
        linarith [cap q hq]
      have obstacleUp (a : Action M U) (x : ℝ) (xp : 0≤x) :
          Upper (fun n => (P n).1*price n x-(P n).2) (F a x) := upper_of_le (pAll x xp)
            (obstacle M pos term a xp _ (fun b => ih _ (a.property b) x xp))
      have result := recover P _ (isCompact_Icc.prod isCompact_Icc) pB _ F recov obstacleUp sp (D.bound U s sp)
      exact upper_of_le (pExact.mono (fun _ e => e.ge)) result

#print axioms upper
end QueryDiscount.EntropyGridLimit
