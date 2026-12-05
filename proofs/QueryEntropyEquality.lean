import QueryEntropyRawRate

namespace QueryDiscount.EntropyEquality
open Finset Filter Cert GridRecursion EntropyActions EntropyRaw EntropyRawRate EntropyGridRate
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

/-- End-to-end equality from the raw query table. The epigraph is evaluated
recursively on one row; no a priori grid approximation, strong duality, or
physical encoding of a supplied flow is assumed. -/
theorem reliability (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (norm : ∑x,M.mass x=1) {t : ℝ} (tp : 0≤t) (interior : ∃p∈body M univ,t<p.1) :
    rate M t=EntropyRawRate.value M t ∧
    Tendsto (fun n : ℕ => -Real.log (1-bestSuccess M t n)/n) atTop (𝓝 (EntropyRawRate.value M t)) := by
  classical
  let π := Finset.univ.inf' (Finset.univ_nonempty (α:=X)) M.mass
  obtain ⟨x,_,eq⟩ := Finset.univ.exists_mem_eq_inf' (Finset.univ_nonempty (α:=X)) M.mass
  have pp : 0<π := by change 0<Finset.univ.inf' _ M.mass;rw [eq];exact pos x
  have floor (x) : π≤M.mass x := inf'_le _ (mem_univ x)
  let I := EntropyRawRate.value M t
  have tail (κ : ℝ) (above : I<κ) : ∀ᶠ n : ℕ in atTop,(π/2)*Real.exp (-κ*n)≤1-bestSuccess M t n := by
    obtain ⟨p,hp,w,k⟩ := near M pos exh t κ interior above
    obtain ⟨N,h⟩ := EntropyRawRate.physical M pos exh norm π pp.le floor p hp tp w k
    filter_upwards [eventually_ge_atTop N] with n hn
    have cap : bestSuccess M t n≤1-(π/2)*Real.exp (-κ*n) := by
      apply csSup_le (achieved_nonempty M (Classical.choice ‹Nonempty Z›) tp n)
      rintro u ⟨T,fit,rfl⟩
      have z := h n hn ⌊t*n⌋₊ (Nat.floor_le (mul_nonneg tp (Nat.cast_nonneg _))) T (fun x => Nat.le_floor (fit x))
      linarith
    linarith
  rcases all_budgets M pos norm tp with ⟨_,sure⟩ | ⟨one,lim⟩
  · obtain ⟨n,h⟩ := (tail (I+1) (by linarith)).exists
    rw [sure,sub_self] at h
    exact False.elim ((not_lt_of_ge h) (by positivity))
  · have ub : rate M t≤I := by
      by_contra! no
      let κ := (rate M t+I)/2
      have above : I<κ := by dsimp [κ];linarith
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
        rw [add_mul,div_mul_cancel₀ _ np.ne'];linarith
      dsimp [κ] at bound;linarith
    have g := geometry M pos exh (Finset.univ:Finset X)
    have axis (u : ℝ) (h : 0≤u) : (-u,0)∈body M univ ∧ (0,u)∈body M univ := by
      obtain ⟨p,hp,w,c⟩ := g.origin
      exact ⟨⟨p,hp,(neg_nonpos.mpr h).trans w,c⟩,⟨p,hp,w,c.trans h⟩⟩
    have member := (reverse M pos exh norm tp one (regions M pos exh) g.convex (EntropyCore.closed g.compact)
      (fun u h => (axis u h).1) (fun u h => (axis u h).2)).2
    have lb : I≤rate M t := csInf_le ⟨0,fun c h => g.cost (t,c) h⟩ member
    have eq := le_antisymm ub lb
    exact ⟨eq,by change Tendsto _ _ (𝓝 I);rw [←eq];exact lim⟩

#print axioms reliability
end QueryDiscount.EntropyEquality
