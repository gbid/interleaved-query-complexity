import QueryEntropyEquality
import QueryEntropyDepth
import QueryEntropyDual

namespace QueryDiscount.EntropyProgram
open Finset Filter Set Cert GridRecursion EntropyActions EntropyRaw EntropyRawRate EntropyTree EntropyUnfold
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

noncomputable def primal (G : Game) (t : ℝ) := sInf {c : ℝ | Flow G 1 t c}
noncomputable def dual (M : Model X Q Z) (t : ℝ) :=
  sSup ((fun s : ℝ => s*t-support M Finset.univ s) '' Set.Ici 0)

/-- At each feasible work level the root entropy infimum is attained and is
exactly the supremum of its nonnegative price dual, including the boundary. -/
theorem duality (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (t : ℝ) (feas : ∃c : ℝ,(t,c)∈body M Finset.univ) :
    (t,EntropyRawRate.value M t)∈body M Finset.univ ∧ EntropyRawRate.value M t=dual M t := by
  let U := (Finset.univ:Finset X)
  let I := EntropyRawRate.value M t
  have g := geometry M pos exh U
  have cl := EntropyCore.closed g.compact
  have closedCost : IsClosed {c : ℝ | (t,c)∈body M U} := cl.preimage (show Continuous (fun c : ℝ => (t,c)) by fun_prop)
  have attained : (t,I)∈body M U := closedCost.csInf_mem feas ⟨0,fun c h => g.cost (t,c) h⟩
  let prices := (fun s : ℝ => s*t-support M U s) '' Set.Ici 0
  have ne : prices.Nonempty := ⟨_,(0:ℝ),Set.mem_Ici.mpr le_rfl,rfl⟩
  have cap : ∀z∈prices,z≤I := by
    rintro z ⟨s,sp,rfl⟩
    have le := (supports M pos exh U s sp).1 (t,I) attained
    change t*s-I≤support M U s at le
    linarith
  have ub : sSup prices≤I := csSup_le ne cap
  refine ⟨attained,le_antisymm ?_ ub⟩
  by_contra! no
  change sSup prices<I at no
  let c := (sSup prices+I)/2
  have ck : c<I := by dsimp [c];linarith
  have outside : (t,c)∉body M U := by
    intro h
    have small : I≤c := csInf_le ⟨0,fun x hx => g.cost (t,x) hx⟩ h
    linarith
  have ax (u : ℝ) (up : 0≤u) : (-u,0)∈body M U ∧ (0,u)∈body M U := by
    obtain ⟨v,hv,w,k⟩ := g.origin
    exact ⟨⟨v,hv,(neg_nonpos.mpr up).trans w,k⟩,⟨v,hv,w,k.trans up⟩⟩
  obtain ⟨s,sp,z,all,gt⟩ := EntropySeparation.separate _ g.convex cl g.origin (fun u h => (ax u h).1)
    (fun u h => (ax u h).2) g.cost t c outside
  obtain ⟨p,hp,e⟩ := (supports M pos exh U s sp).2
  have upper := all p hp
  have b := le_csSup (s:=prices) ⟨I,cap⟩ (show (s*t-support M U s)∈prices from ⟨s,sp,rfl⟩)
  dsimp only [c] at gt
  linarith

/-- The literal reach-scaled cone also has attainment and strong duality at
every feasible nonnegative budget, including the deterministic depth. -/
theorem flowDuality (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    {G : Game} (rep : Represents M Finset.univ G) {t : ℝ} (tp : 0≤t) (feas : ∃c : ℝ,Flow G 1 t c) :
    Flow G 1 t (primal G t) ∧ primal G t=dual M t := by
  obtain ⟨k,hk⟩ := feas
  have eqRegion : {k : ℝ | Flow G 1 t k}={k : ℝ | (t,k)∈body M Finset.univ} :=
    Set.ext (fun k => flow M pos exh rep tp k)
  have val : primal G t=EntropyRawRate.value M t := congrArg sInf eqRegion
  have bound := duality M pos exh t ⟨k,(flow M pos exh rep tp k).mp hk⟩
  rw [val]
  exact ⟨(flow M pos exh rep tp _).mpr bound.1,bound.2⟩

/-- All large-product operational, one-row cone-program, and dual values agree.
The finite game is constructed from the raw query table and every permitted
action is included at every unresolved history. -/
theorem formula (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (norm : ∑x,M.mass x=1) :
    ∃G : Game,Represents M Finset.univ G ∧ Nominal G ∧ ∀t : ℝ,0≤t → t<EntropyDepth.depth G →
      rate M t=primal G t ∧ primal G t=dual M t ∧ Flow G 1 t (primal G t) ∧
      Tendsto (fun n : ℕ => -Real.log (1-bestSuccess M t n)/n) atTop (𝓝 (primal G t)) := by
  obtain ⟨G,rep⟩ := construct M exh Finset.univ
  refine ⟨G,rep,EntropyUnfold.nominal M pos rep,?_⟩
  intro t tp td
  obtain ⟨c,hc⟩ := EntropyDepth.feasible G
  have highest := ((robust M pos exh rep _ _).mp hc).2
  have room : ∃p∈body M Finset.univ,t<p.1 := ⟨_,highest,td⟩
  have tight : (t,c)∈body M Finset.univ := by
    obtain ⟨u,hu,uw,uc⟩ := highest
    exact ⟨u,hu,td.le.trans uw,uc⟩
  have eqRegion : {k : ℝ | Flow G 1 t k}={k : ℝ | (t,k)∈body M Finset.univ} :=
    Set.ext (fun k => flow M pos exh rep tp k)
  have val : primal G t=EntropyRawRate.value M t := congrArg sInf eqRegion
  have operational := EntropyEquality.reliability M pos exh norm tp room
  have eq := duality M pos exh t ⟨_,tight⟩
  rw [val]
  exact ⟨operational.1,eq.2,(flow M pos exh rep tp _).mpr eq.1,operational.2⟩

#print axioms duality
#print axioms flowDuality
#print axioms formula
end QueryDiscount.EntropyProgram
