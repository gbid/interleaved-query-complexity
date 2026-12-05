import Mathlib

open Set Filter Topology
namespace ReliabilityEnvelopeReview

/-- Exhausting a ray by compact intervals commutes with the convex-minorant
recursion once the finite obstacles converge from above. -/
theorem ray_hull (A O : ℕ → ℝ → ℝ) (ψ obstacle : ℝ → ℝ)
    (conv : ∀ n : ℕ, ConvexOn ℝ (Icc 0 (n:ℝ)) (A n))
    (below : ∀ (n : ℕ) x, x ∈ Icc 0 (n:ℝ) → A n x ≤ O n x)
    (above : ∀ (n : ℕ) x, x ∈ Icc 0 (n:ℝ) → obstacle x ≤ O n x)
    (greatest : ∀ (n : ℕ) f, ConvexOn ℝ (Icc 0 (n:ℝ)) f →
      (∀ x ∈ Icc 0 (n:ℝ), f x ≤ O n x) → ∀ x ∈ Icc 0 (n:ℝ), f x ≤ A n x)
    (la : ∀ x ∈ Ici (0:ℝ), Tendsto (fun n => A n x) atTop (𝓝 (ψ x)))
    (lo : ∀ x ∈ Ici (0:ℝ), Tendsto (fun n => O n x) atTop (𝓝 (obstacle x))) :
    ConvexOn ℝ (Ici 0) ψ ∧ (∀ x ∈ Ici 0, ψ x ≤ obstacle x) ∧
    ∀ f, ConvexOn ℝ (Ici 0) f → (∀ x ∈ Ici 0, f x ≤ obstacle x) →
      ∀ x ∈ Ici 0, f x ≤ ψ x := by
  refine ⟨⟨convex_Ici _, ?_⟩, ?_, ?_⟩
  · intro x hx y hy a b ha hb hab
    obtain ⟨m, hm⟩ := exists_nat_ge (max x y)
    have hxy : a • x + b • y ∈ Ici (0:ℝ) := (convex_Ici (0:ℝ)) hx hy ha hb hab
    apply le_of_tendsto_of_tendsto (la _ hxy) (((la _ hx).const_smul a).add ((la _ hy).const_smul b))
    filter_upwards [eventually_ge_atTop m] with n hn
    have hc : (m:ℝ) ≤ n := by exact_mod_cast hn
    exact (conv n).2 ⟨hx, (le_max_left _ _).trans (hm.trans hc)⟩
      ⟨hy, (le_max_right _ _).trans (hm.trans hc)⟩ ha hb hab
  · intro x hx
    obtain ⟨m, hm⟩ := exists_nat_ge x
    apply le_of_tendsto_of_tendsto (la x hx) (lo x hx)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact below n x ⟨hx,hm.trans (by exact_mod_cast hn)⟩
  · intro f hf hfo x hx
    obtain ⟨m, hm⟩ := exists_nat_ge x
    apply ge_of_tendsto (la x hx)
    filter_upwards [eventually_ge_atTop m] with n hn
    exact greatest n f (hf.subset (fun _ hx => hx.1) (convex_Icc _ _))
      (fun z hz => (hfo z hz.1).trans (above n z hz)) x ⟨hx,hm.trans (by exact_mod_cast hn)⟩

#print axioms ray_hull
end ReliabilityEnvelopeReview
