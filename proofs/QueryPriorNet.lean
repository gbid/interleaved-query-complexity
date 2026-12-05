import QueryWorstReliability
namespace QueryDiscount.Cert
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
structure Law (X : Type) [Fintype X] where
  p : X→ℝ
  nn : ∀x,0≤p x
  norm : ∑x,p x=1
noncomputable def LModel (M : Model X Q Z) (p : Law X) := reweight M p.p p.nn
noncomputable def iidErr (M : Model X Q Z) (p : Law X) (t : ℝ) (n) := 1-bestSuccess (LModel M p) t n
theorem iid_bounds (M : Model X Q Z) (p : Law X) {t : ℝ} (tp : 0≤t) (n) : 0≤ iidErr M p t n ∧ iidErr M p t n≤1 := by
  have b := sandwich (LModel M p) (m:=0) le_rfl p.nn p.norm tp n
  exact ⟨by simpa [iidErr] using b.1,b.2.trans (c_bounds _ p.norm n _).2⟩
theorem prior_domination (M : Model X Q Z) (p q : Law X) {a t : ℝ} (ap : 0≤a) (tp : 0≤t)
    (dom : ∀x,a*p.p x≤q.p x) (n : ℕ) : a^n*iidErr M p t n≤ iidErr M q t n := by
  classical
  let P := LModel M p
  let U := LModel M q
  let A := copies P (Fin n)
  let B := copies U (Fin n)
  have change_mass (x : Fin n→X) : a^n*A.mass x≤B.mass x := by
    change a^n*(∏i,p.p (x i))≤∏i,q.p (x i)
    rw [show a^n=∏_i : Fin n,a by simp,←prod_mul_distrib]
    exact prod_le_prod₀ (fun i _ => mul_nonneg ap (p.nn _)) (fun i _ => dom _)
  have total (q : Law X) : ∑x : Fin n→X,(copies (LModel M q) (Fin n)).mass x=1 := by
    change (∑x : Fin n→X,∏i,q.p (x i))=1;rw [←Fintype.prod_sum];simp [q.norm]
  have loss (q : Law X) (T : Tree (Fin n×Q) (Fin n→Z)) :
      let N := copies (LModel M q) (Fin n)
      (∑x,N.mass x*(1-successAt N x T))=1-successMass N (blocks univ n) T := by
    intro N;simp_rw [mul_sub,mul_one,sum_sub_distrib];rw [show (∑x,N.mass x)=1 from total q]
    congr 1;simp only [successMass,blocks,Fintype.piFinset_univ]
    apply sum_congr rfl;intro x _;unfold successAt accepted;split <;> simp
  have up : bestSuccess U t n≤1-a^n*iidErr M p t n := by
    apply csSup_le (achieved_nonempty U (Classical.choice ‹Nonempty Z›) tp n)
    rintro u ⟨T,fit,rfl⟩
    have mass (x : Fin n→X) : a^n*(A.mass x*(1-successAt A x T))≤B.mass x*(1-successAt B x T) := by
      rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (change_mass x) (by unfold successAt;split <;> norm_num)
    have h := sum_le_sum (s:=univ) (fun x _ => mass x)
    rw [←mul_sum,loss p T,loss q T] at h
    have mem : successMass A (blocks univ n) T∈achievable P t n := ⟨T,fit,rfl⟩
    have z := le_csSup (upper_one P p.norm t n) mem
    have e : iidErr M p t n≤1-successMass A (blocks univ n) T := sub_le_sub_left z 1
    linarith [(mul_le_mul_of_nonneg_left e (pow_nonneg ap n)).trans h]
  change _≤1-bestSuccess U t n;linarith
noncomputable def grid (K : ℕ) (c : X→Fin (K+1)) : Law X := by
  let w (x:X) : ℝ := (c x).val+1
  let d := ∑x,w x
  have dp : 0<d := by dsimp [d];apply sum_pos;intro x _;dsimp [w];positivity;exact univ_nonempty
  exact ⟨fun x => w x/d,fun x => div_nonneg (by dsimp [w];positivity) dp.le,by rw [←sum_div];exact div_self dp.ne'⟩
theorem grid_pos (K) (c : X→Fin (K+1)) (x) : 0<(grid K c).p x := by
  unfold grid;dsimp;apply div_pos (by positivity);apply sum_pos;intro i _;positivity;exact univ_nonempty
theorem grid_covers (K : ℕ) (kp : 0<K) (p : Law X) : ∃ c : X→Fin (K+1),∀x,
    ((K:ℝ)/(K+Fintype.card X))*(p.p x)≤(grid K c).p x := by
  have one (x) : p.p x≤1 := (single_le_sum (fun y _ => p.nn y) (mem_univ x)).trans_eq p.norm
  let c (x:X) : Fin (K+1) := ⟨⌊(K:ℝ)*p.p x⌋₊,Nat.lt_succ_of_le (Nat.floor_le_of_le
    (by simpa using mul_le_mul_of_nonneg_left (one x) (Nat.cast_nonneg (α:=ℝ) K)))⟩
  let w (x:X) : ℝ := (c x).val+1
  let d := ∑x,w x
  have dp : 0<d := by dsimp [d];apply sum_pos;intro x _;dsimp [w];positivity;exact univ_nonempty
  have ub : d≤(K:ℝ)+Fintype.card X := calc
    _ ≤ ∑x,((K:ℝ)*p.p x+1) := sum_le_sum (fun x _ => add_le_add_left (Nat.floor_le (mul_nonneg (Nat.cast_nonneg K) (p.nn x))) 1)
    _ = _ := by rw [sum_add_distrib,←mul_sum,p.norm,mul_one];simp
  refine ⟨c,fun x => ?_⟩
  change _≤w x/d
  have val : (K:ℝ)*p.p x≤w x := (Nat.lt_floor_add_one _).le
  have v := div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg (α:=ℝ) K) (p.nn x)) dp ub
  calc
    _ = ((K:ℝ)*p.p x)/(K+Fintype.card X) := by ring
    _ ≤ _ := v.trans (div_le_div_of_nonneg_right val dp.le)
noncomputable def rootErr (M : Model X Q Z) (p : Law X) (t : ℝ) (n : ℕ) := (iidErr M p t n)^((n:ℝ)⁻¹)
noncomputable def iidBase (M : Model X Q Z) (p : Law X) (t : ℝ) :=
  if curve (LModel M p) t 1=0 then 0 else Real.exp (-rate (LModel M p) t)
theorem root_limit (M : Model X Q Z) (p : Law X) (pp : ∀x,0<p.p x) {t : ℝ} (tp : 0≤t) :
    Tendsto (rootErr M p t) atTop (𝓝 (iidBase M p t)) := by
  rcases all_budgets (LModel M p) pp p.norm tp with ⟨z,all⟩|⟨pos,lim⟩
  · rw [iidBase,if_pos z];apply tendsto_congr' _ |>.mpr tendsto_const_nhds
    filter_upwards [eventually_gt_atTop 0] with n np
    simp [rootErr,iidErr,all,Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr np.ne'))]
  · rw [iidBase,if_neg pos.ne']
    have lim' := Real.continuous_exp.continuousAt.tendsto.comp lim.neg
    apply tendsto_congr' _ |>.mpr lim'
    filter_upwards [eventually_gt_atTop 0] with n np
    let m := univ.inf' (univ_nonempty : (univ:Finset X).Nonempty) p.p
    obtain ⟨x,_,e⟩ := exists_mem_eq_inf' (univ_nonempty : (univ:Finset X).Nonempty) p.p
    have mp : 0<m := by change 0<univ.inf' _ p.p;rw [e];exact pp x
    have low := (sandwich (LModel M p) mp.le (fun y => inf'_le _ (mem_univ y)) p.norm tp n).1
    have vp : 0< iidErr M p t n := (mul_pos mp (positive _ tp pos n np)).trans_le low
    change _=Real.exp (-(-Real.log (iidErr M p t n)/n))
    rw [rootErr,Real.rpow_def_of_pos vp];congr 1;ring
#print axioms prior_domination
#print axioms grid_covers
#print axioms root_limit
end QueryDiscount.Cert
