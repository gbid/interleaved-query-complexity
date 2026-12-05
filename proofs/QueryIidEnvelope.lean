import QueryPriorNet
namespace QueryDiscount.Cert
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
noncomputable def oracleRoot (M : Model X Q Z) (t : ℝ) (n) := sSup (Set.range (fun p : Law X => rootErr M p t n))
noncomputable def oracleBase (M : Model X Q Z) (t : ℝ) :=
  sSup {v : ℝ | ∃p : Law X,(∀x,0<p.p x) ∧ v=iidBase M p t}
theorem root_bounds (M : Model X Q Z) (p : Law X) {t : ℝ} (tp : 0≤t) (n) :
    0≤rootErr M p t n ∧ rootErr M p t n≤1 := by
  obtain ⟨l,h⟩ := iid_bounds M p tp n
  exact ⟨Real.rpow_nonneg l _,Real.rpow_le_one l h (by positivity)⟩
theorem root_dom (M : Model X Q Z) (p q : Law X) {a t : ℝ} (ap : 0≤a) (tp : 0≤t) (dom : ∀x,a*p.p x≤q.p x)
    {n : ℕ} (np : 0<n) : a*rootErr M p t n≤rootErr M q t n := by
  have v := Real.rpow_le_rpow (mul_nonneg (pow_nonneg ap n) (iid_bounds M p tp n).1) (prior_domination M p q ap tp dom n) (by positivity : 0≤(n:ℝ)⁻¹)
  rwa [Real.mul_rpow (pow_nonneg ap n) (iid_bounds M p tp n).1,Real.pow_rpow_inv_natCast ap np.ne'] at v

theorem oracle_limit (M : Model X Q Z) {t : ℝ} (tp : 0≤t) :
    Tendsto (oracleRoot M t) atTop (𝓝 (oracleBase M t)) := by
  classical
  let S := {v : ℝ | ∃p : Law X,(∀x,0<p.p x) ∧ v=iidBase M p t}
  let O := oracleBase M t
  have non : S.Nonempty := ⟨_,grid 1 (fun _ => 0),grid_pos _ _,rfl⟩
  have bnd : BddAbove S := ⟨1,by
    rintro u ⟨p,h,rfl⟩
    exact le_of_tendsto_of_tendsto (root_limit M p h tp) tendsto_const_nhds (Eventually.of_forall (fun n => (root_bounds M p tp n).2))⟩
  have dom (p : Law X) (pos : ∀x,0<p.p x) : iidBase M p t≤O := le_csSup bnd ⟨p,pos,rfl⟩
  have each (p : Law X) (n : ℕ) : rootErr M p t n≤oracleRoot M t n := by
    unfold oracleRoot;apply le_csSup
    · exact ⟨1,by rintro _ ⟨q,rfl⟩;exact (root_bounds M q tp n).2⟩
    · exact ⟨p,rfl⟩
  rw [tendsto_order]
  constructor
  · intro l lt
    obtain ⟨v,⟨p,pp,rfl⟩,high⟩ := (lt_csSup_iff bnd non).mp lt
    exact ((root_limit M p pp tp).eventually_const_lt high).mono (fun n h => h.trans_le (each p n))
  · intro l lt
    let ε := (l-O)/3
    have ep : 0<ε := by dsimp [ε,O];linarith
    have small := (tendsto_const_div_atTop_nhds_zero_nat (Fintype.card X:ℝ)).eventually_lt_const ep
    obtain ⟨K,approx,kp⟩ := (small.and (eventually_gt_atTop 0)).exists
    let a : ℝ := K/(K+Fintype.card X)
    have kpos := Nat.cast_pos (α:=ℝ).mpr kp
    have ds : 0≤(Fintype.card X:ℝ) := Nat.cast_nonneg _
    have denom : 0<(K:ℝ)+Fintype.card X := by linarith
    have ap : 0≤a := by dsimp [a];positivity
    have as' : a≤1 := (div_le_one denom).mpr (by linarith)
    have near : 1-a<ε := by
      have frac := div_le_div_of_nonneg_left ds kpos (show (K:ℝ)≤K+Fintype.card X by linarith)
      have eq : 1-a=(Fintype.card X:ℝ)/(K+Fintype.card X) := by dsimp [a];field_simp;ring
      exact eq ▸ frac.trans_lt approx
    have gridnear : ∀ᶠ n : ℕ in atTop,∀c∈(univ : Finset (X→Fin (K+1))),rootErr M (grid K c) t n<O+ε :=
      (eventually_all_finset _).mpr (fun c _ => (root_limit M (grid K c) (grid_pos _ _) tp).eventually_lt_const
        ((dom (grid K c) (grid_pos _ _)).trans_lt (by linarith)))
    filter_upwards [gridnear,eventually_gt_atTop 0] with n neargrid np
    suffices le : oracleRoot M t n≤O+2*ε by
      exact le.trans_lt (by dsimp [ε,O];linarith)
    unfold oracleRoot;apply csSup_le (show (Set.range (fun p : Law X => rootErr M p t n)).Nonempty from ⟨_,grid 1 (fun _ => 0),rfl⟩)
    rintro v ⟨p,rfl⟩
    obtain ⟨c,covered⟩ := grid_covers K kp p
    have mult := root_dom M p (grid K c) ap tp covered np
    have bound := (root_bounds M p tp n).2
    have diff := mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr as')
    have high := neargrid c (mem_univ _)
    nlinarith
#print axioms oracle_limit
theorem base_lipschitz (M : Model X Q Z) (p q : Law X) {t m d : ℝ} (tp : 0≤t)
    (mp : 0<m) (dp : 0≤d) (lo : ∀x,m≤p.p x ∧ m≤q.p x) (near : ∀x,|p.p x-q.p x|≤d) :
    |iidBase M p t-iidBase M q t|≤d/m := by
  have side (p q : Law X) (floor : ∀x,m≤p.p x ∧ m≤q.p x) (close : ∀x,p.p x-q.p x≤d) :
      iidBase M p t-iidBase M q t≤d/m := by
    have pp x := mp.trans_le (floor x).1
    have qp x := mp.trans_le (floor x).2
    have lp := root_limit M p pp tp
    have lq := root_limit M q qp tp
    have up : iidBase M p t≤1 := le_of_tendsto_of_tendsto lp tendsto_const_nhds (Eventually.of_forall (fun n => (root_bounds M p tp n).2))
    have low : 0≤ iidBase M q t := le_of_tendsto_of_tendsto tendsto_const_nhds lq (Eventually.of_forall (fun n => (root_bounds M q tp n).1))
    by_cases large : m≤d
    · linarith [(one_le_div mp).mpr large]
    let a := 1-d/m
    have ap : 0≤a := sub_nonneg.mpr ((div_le_one mp).mpr (le_of_not_ge large))
    have c (x) : a*p.p x≤q.p x := by
      have z := mul_le_mul_of_nonneg_left (floor x).1 (div_nonneg dp mp.le)
      rw [div_mul_cancel₀ _ mp.ne'] at z;dsimp [a];nlinarith [close x]
    have b : a*iidBase M p t≤ iidBase M q t := le_of_tendsto_of_tendsto (lp.const_mul a) lq
      ((eventually_gt_atTop 0).mono (fun n np => root_dom M p q ap tp c np))
    have z := mul_le_mul_of_nonneg_left up (div_nonneg dp mp.le)
    dsimp [a] at b;nlinarith
  apply abs_le.mpr
  constructor
  · have s := side q p (fun x => (lo x).symm) (fun x => by linarith [(abs_le.mp (near x)).1])
    linarith
  · exact side p q lo (fun x => (abs_le.mp (near x)).2)
#print axioms base_lipschitz
end QueryDiscount.Cert
