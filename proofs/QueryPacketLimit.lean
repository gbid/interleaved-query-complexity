import QueryPacketInventory

namespace QueryDiscount.PacketLimit
open Filter
open scoped Topology

/-- Turn horizontally shifted game comparisons and a uniform root translation
modulus into explicit, unshifted error bars. -/
theorem enclosure (V : ℝ→ℝ) (G : ℝ) (modulus : ∀u v,|V u-V v|≤G*|u-v|)
    (c x y errL errU low high : ℝ) (lb : V x-errL≤low) (ub : high≤V y+errU) :
    V c-(G*|c-x|+errL)≤low ∧ high≤V c+(G*|y-c|+errU) := by
  have a := (abs_le.mp (modulus c x)).2
  have b := (abs_le.mp (modulus y c)).2
  exact ⟨by linarith,by linarith⟩

/-- No limit of the game values or of the physical sequence is assumed.
Uniformly shrinking bounds around the two physical extremal limits give both
limits and retain the same computable mesh error around the common value. -/
theorem identify (physical game err : ℕ→ℝ) (bounded : ∀n,0≤physical n ∧ physical n≤1)
    (small : Tendsto err atTop (𝓝 0))
    (bounds : ∀ᶠ k in atTop, game k-err k≤liminf physical atTop ∧ limsup physical atTop≤game k+err k) :
    ∃s : ℝ,Tendsto physical atTop (𝓝 s) ∧ Tendsto game atTop (𝓝 s) ∧
      ∀ᶠ k in atTop,|game k-s|≤err k := by
  have hi : atTop.IsBoundedUnder (·≤·) physical := ⟨1,by simpa only [eventually_map] using Eventually.of_forall (fun n => (bounded n).2)⟩
  have lo : atTop.IsBoundedUnder (·≥·) physical := ⟨0,by simpa only [eventually_map] using Eventually.of_forall (fun n => (bounded n).1)⟩
  let s := liminf physical atTop
  have gap : limsup physical atTop-s≤0 := by
    have right : Tendsto (fun k => err k+err k) atTop (𝓝 0) := by simpa using small.add small
    apply le_of_tendsto_of_tendsto tendsto_const_nhds right
    filter_upwards [bounds] with k b
    change limsup physical atTop-liminf physical atTop≤_
    linarith [b.1,b.2]
  have se : limsup physical atTop=s := le_antisymm (by linarith) (liminf_le_limsup hi lo)
  have both : ∀ᶠ k in atTop,s-err k≤game k ∧ game k≤s+err k := by
    filter_upwards [bounds] with k b
    change game k-err k≤s ∧ _ at b
    rw [se] at b
    exact ⟨by linarith [b.2],by linarith [b.1]⟩
  refine ⟨s,tendsto_of_le_liminf_of_limsup_le le_rfl se.le hi lo,?_,?_⟩
  · have low : Tendsto (fun k => s-err k) atTop (𝓝 s) := by simpa using (tendsto_const_nhds (x:=s)).sub small
    have upper : Tendsto (fun k => s+err k) atTop (𝓝 s) := by simpa using (tendsto_const_nhds (x:=s)).add small
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' low upper (both.mono fun _ h => h.1) (both.mono fun _ h => h.2)
  · filter_upwards [both] with k h; exact abs_le.mpr ⟨by linarith [h.1],by linarith [h.2]⟩

#print axioms enclosure
#print axioms identify
end QueryDiscount.PacketLimit
