import QueryEntropyGridLimit
import QueryReliability

namespace QueryDiscount.EntropyGridRate
open Finset Filter Set Cert GridSupport GridGeometry GridRecursion GridCompact GridLines GridObstacles EntropyActions EntropyGridLimit
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

theorem finiteprice (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (norm : ∑x,M.mass x=1) {t : ℝ} (tp : 0≤t) (one : 0<curve M t 1) {h : ℝ} (hm : 0≤h) (N j : ℕ) (jn : j≤N) :
    (h*j)*t-profile M h N univ j ≤ rate M t := by
  let v := profile M h N univ j
  have limiting := ((limit tp).const_mul (h*j)).sub_const v
  apply le_of_tendsto_of_tendsto limiting (cert_limit M norm tp one)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n np
  let S := fun _ : Fin n => (univ:Finset X)
  have bound := GridRecursion.physical M pos exh hm N (index n t) S j jn
  rw [EnvelopeContact.bound_eq] at bound
  have raw : curve M t n ≤ Real.exp (n*v-h*(index n t)*j) := by
    simpa [curve,C,S,mass,localMass,norm,v,index] using bound
  have cmp := Real.log_le_log (positive M tp one n np) raw
  rw [Real.log_exp] at cmp
  have np' : 0<(n:ℝ) := Nat.cast_pos.mpr np
  apply (le_div_iff₀ np').mpr
  change ((h*j)*((index n t:ℝ)/n)-v)*n≤_
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ np'.ne']
  linarith

theorem support_bound (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (norm : ∑x,M.mass x=1) {t : ℝ} (tp : 0≤t) (one : 0<curve M t 1) (D : Regions M) :
    ∀s,0≤s → s*t-D.ψ univ s≤rate M t := by
  intro s sp
  have grid : ∀ᶠ n in atTop,price n s*t-rate M t≤sample M univ n s := by
    filter_upwards [inside sp] with n hn
    have H := finiteprice M pos exh norm tp one (show 0≤1/(n:ℝ) by positivity) (n*n) (index n s) hn.le
    change (index n s:ℝ)/n*t-rate M t≤profile M (1/n) (n*n) univ (index n s)
    rw [div_eq_inv_mul,one_div];rw [one_div] at H;linarith
  have le := limit_le (upper_of_le grid (EntropyGridLimit.upper M pos exh D univ s sp))
    (((limit sp).mul_const t).sub_const (rate M t))
  linarith

/-- The actual optimal n-row failure exponent belongs to the one-row epigraph
at the physical budget whenever its closed convex root is the indicated body. -/
theorem reverse (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (norm : ∑x,M.mass x=1) {t : ℝ} (tp : 0≤t) (one : 0<curve M t 1) (D : Regions M)
    (cv : Convex ℝ (D.S univ)) (cl : IsClosed (D.S univ))
    (down : ∀u : ℝ,0≤u → (-u,0)∈D.S univ) (up : ∀u : ℝ,0≤u → (0,u)∈D.S univ) :
    (Tendsto (fun n : ℕ => -Real.log (1-bestSuccess M t n)/n) atTop (𝓝 (rate M t))) ∧ (t,rate M t)∈D.S univ := by
  refine ⟨failure_limit M pos norm tp one,?_⟩
  by_contra no
  obtain ⟨s,sp,z,cap,strict⟩ := EntropySeparation.separate _ cv cl (D.origin _) down up (D.cost _) t _ no
  obtain ⟨w,hw,eq⟩ := D.attained univ s sp
  have le := support_bound M pos exh norm tp one D s sp
  have ub := cap w hw
  linarith

#print axioms finiteprice
#print axioms reverse
end QueryDiscount.EntropyGridRate
