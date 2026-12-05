import QueryGridGeometry
import QueryGridCompact

namespace QueryDiscount.GridLines
open Finset Filter Set Cert GridSupport GridGeometry GridRecursion GridCompact
open scoped Topology
variable {X Q Z : Type} [Fintype Q] [Fintype Z]
noncomputable def sample (M : Model X Q Z) (U : Finset X) (n : ℕ) (s : ℝ) :=
  profile M (1/n) (n*n) U (index n s)

/-- At any fixed nonnegative price, the raw physical grid has supporting lines
with both coefficients in an n-independent compact rectangle. -/
theorem lines (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (U : Finset X) {s : ℝ} (sp : 0≤s) :
    ∃P : ℕ→ℝ×ℝ,
      (∀ᶠ n in atTop,P n∈Set.Icc (0:ℝ) (2*U.card) ×ˢ Set.Icc (0:ℝ) (2*U.card*s)) ∧
      (∀ᶠ n in atTop,(P n).1*price n s-(P n).2=sample M U n s) ∧
      ∀x,0≤x → ∀ᶠ n in atTop,(P n).1*price n x-(P n).2≤sample M U n x := by
  classical
  let ok (n : ℕ) (p : ℝ×ℝ) := p∈Set.Icc (0:ℝ) (2*U.card) ×ˢ Set.Icc (0:ℝ) (2*U.card*s) ∧
    p.1*price n s-p.2=sample M U n s ∧
    ∀k≤n*n,p.1*(k/n)-p.2≤profile M (1/n) (n*n) U k
  have avail : ∀ᶠ n : ℕ in atTop,∃p,ok n p := by
    filter_upwards [inside sp,eventually_gt_atTop (0:ℕ),tendsto_natCast_atTop_atTop.eventually_gt_atTop (2*s)] with n inner np ns
    let j := index n s
    let v := profile M (1/n) (n*n) U
    have Np : (0:ℝ)<n := Nat.cast_pos.mpr np
    have hp : (0:ℝ)≤1/n := by positivity
    have jn : j<n*n := inner
    have base := upper M pos exh hp (n*n) 0 (Nat.zero_le _) U
    have zero : v 0=0 := le_antisymm (by simpa [v] using base) (profile_nonneg M pos hp _ _ _)
    obtain ⟨a,ap,ha⟩ := supporting (v:=v) jn (convex M pos exh hp _ _) zero (profile_nonneg M pos hp _ _ _)
    let w := a*n
    let c := w*price n s-v j
    have wp : 0≤w := mul_nonneg ap Np.le
    have loc (k : ℕ) : w*((k:ℝ)/n)=a*k := by dsimp [w];field_simp
    have jc : w*price n s=a*j := loc j
    have affine (k : ℕ) (hk : k≤n*n) : w*((k:ℝ)/n)-c≤v k := by
      rw [loc];dsimp only [c];rw [jc];linarith [ha k hk]
    have cp : 0≤c := by simpa [zero] using affine 0 (Nat.zero_le _)
    have hprice : price n s≤s := by
      apply (div_le_iff₀ Np).mpr
      exact Nat.floor_le (mul_nonneg sp Np.le)
    have endp := affine (n*n) le_rfl
    have max := upper M pos exh hp (n*n) (n*n) le_rfl U
    have e1 : ((n*n:ℕ):ℝ)/n=n := by push_cast;field_simp
    have e2 : (1/(n:ℝ))*((n*n:ℕ):ℝ)=n := by push_cast;field_simp
    rw [e1] at endp;rw [e2] at max
    have priceCost : c≤w*s := by
      dsimp [c];linarith [mul_le_mul_of_nonneg_left hprice wp,profile_nonneg M pos hp (n*n) U j]
    have wc : w≤2*U.card := by
      by_contra! no
      have q := mul_lt_mul_of_pos_right no Np
      have q2 := mul_le_mul_of_nonneg_left (le_of_lt ns) wp
      change v (n*n)≤(U.card:ℝ)*n at max
      nlinarith
    have fit : ok n (w,c) :=
      ⟨⟨⟨wp,wc⟩,⟨cp,priceCost.trans (mul_le_mul_of_nonneg_right wc sp)⟩⟩,by dsimp [c,v,j,sample];ring,affine⟩
    exact ⟨_,fit⟩
  let P (n : ℕ) := if H : ∃p,ok n p then H.choose else (0,0)
  have works : ∀ᶠ n in atTop,ok n (P n) := avail.mono (fun n h => by dsimp only [P];rw [dif_pos h];exact h.choose_spec)
  exact ⟨P,works.mono (fun _ h => h.1),works.mono (fun _ h => h.2.1),
    fun x xp => (works.and (inside xp)).mono (fun n ⟨h,i⟩ => h.2.2 _ i.le)⟩

#print axioms lines
end QueryDiscount.GridLines
