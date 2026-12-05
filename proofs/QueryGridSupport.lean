import QueryGridMinorant
import Mathlib.Analysis.SpecificLimits.Basic

namespace QueryDiscount.GridSupport
open Finset Filter Set
open scoped Topology

private theorem walk {f : ℕ→ℝ} {a b : ℕ} (ab : a≤b) (h : ∀k,a≤k → k<b → f k≤f (k+1)) : f a≤f b := by
  induction b,ab using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (ih (fun u hu v => h u hu (by omega))).trans (h k hk (by omega))

theorem supporting {N j : ℕ} {v : ℕ→ℝ} (hj : j<N)
    (cv : ∀k,0<k → k<N → 2*v k≤v (k-1)+v (k+1))
    (v0 : v 0=0) (v1 : 0≤v 1) :
    ∃a≥0,∀k≤N,v j+a*((k:ℝ)-j)≤v k := by
  let d (i : ℕ) := v (i+1)-v i
  have mono {i k : ℕ} (ik : i≤k) (kn : k<N) : d i≤d k := by
    apply walk ik
    intro m _ ml
    have H := cv (m+1) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at H
    dsimp [d];linarith
  have nonneg : 0≤d j := (show 0≤d 0 by simpa [d,v0] using v1).trans (mono (Nat.zero_le _) hj)
  refine ⟨d j,nonneg,fun k kn => ?_⟩
  rcases le_total j k with jk|kj
  · have H := walk (f:=fun i => v i-d j*i) jk (fun m jm mk => by
      have h := mono jm (by omega : m<N)
      dsimp [d] at h;push_cast;linarith)
    linarith
  · have H := walk (f:=fun i => d j*i-v i) kj (fun m _ mj => by
      have h := mono mj.le hj
      dsimp [d] at h;push_cast;linarith)
    linarith

noncomputable def index (n : ℕ) (s : ℝ) := ⌊s*n⌋₊
noncomputable def price (n : ℕ) (s : ℝ) := (index n s : ℝ)/n

theorem limit {s : ℝ} (sp : 0≤s) : Tendsto (fun n : ℕ => price n s) atTop (𝓝 s) := by
  simpa [price,index,Function.comp_def] using (tendsto_nat_floor_mul_div_atTop sp).comp tendsto_natCast_atTop_atTop

theorem inside {s : ℝ} (sp : 0≤s) : ∀ᶠ n : ℕ in atTop,index n s<n*n := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop s,eventually_gt_atTop (0:ℕ)] with n hn np
  apply Nat.floor_lt (mul_nonneg sp (Nat.cast_nonneg _)) |>.mpr
  push_cast
  exact mul_lt_mul_of_pos_right hn (Nat.cast_pos.mpr np)

#print axioms supporting
#print axioms limit
end QueryDiscount.GridSupport
