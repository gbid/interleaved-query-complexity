import QueryWorstReliability
import QueryReliabilityConvex
namespace QueryDiscount.Cert
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
theorem worst_price (M : Model X Q Z) {s t : ℝ} (le : s≤t) (n) : Ew M t n≤Ew M s n := by
  let L := copies M (Fin n)
  have subset : guaranteedBudget L ⌊s*n⌋₊⊆guaranteedBudget L ⌊t*n⌋₊ := by
    rintro u ⟨A,h,v⟩;exact ⟨A,fun r hr x => (h r hr x).trans (Nat.floor_mono (mul_le_mul_of_nonneg_right le (Nat.cast_nonneg _))),v⟩
  have cmp := csSup_le_csSup (budget_ceiling L _) ⟨_,budget_nonempty L _⟩ subset
  change 1-sSup (guaranteedBudget L _)≤1-sSup (guaranteedBudget L _);linarith
theorem worst_positive (M : Model X Q Z) {t : ℝ} (tp : 0≤t) (one : 0<Ew M t 1) {n : ℕ} (np : 0<n) : 0<Ew M t n := by
  have nz : 0<curve (flat M) t 1 := by
    by_contra! h
    exact one.ne' ((flat_link M 1 _).2 (le_antisymm h (c_bounds _ (flat_norm M) 1 _).1))
  exact (mul_pos (by positivity : 0<(Fintype.card X:ℝ)⁻¹) (positive _ tp nz n np)).trans_le (flat_link M n _).1
theorem hard_pair (M : Model X Q Z) (j k : ℕ) :
    ∃ (p : X→ℝ) (pp : ∀x,0<p x),(∑x,p x)=1 ∧
      let U := reweight M p (fun x => (pp x).le)
      err M j/4≤C U 1 j ∧ err M k/4≤C U 1 k := by
  obtain ⟨v,vp,vn,first⟩ := finite_hard M j
  obtain ⟨w,wp,wn,second⟩ := finite_hard M k
  let p x := v x/4+w x/4+(Fintype.card X:ℝ)⁻¹/2
  have pp x : 0<p x := by dsimp [p];positivity [vp x,wp x]
  have pn : ∑x,p x=1 := by
    simp [p,sum_add_distrib,←sum_div,vn,wn];field_simp;ring
  let U := reweight M p (fun x => (pp x).le)
  have one (l : ℕ) (u : X→ℝ) (dom : ∀x,u x/4≤p x)
      (hard : ∀T : Tree Q Z,(∀x,T.depth M.test x≤l)→err M l≤∑x,u x*(1-successAt M x T)) :
      err M l/4≤C U 1 l := by
    obtain ⟨P,fit,cc⟩ := single_decoder U pn l
    apply (div_le_div_of_nonneg_right (hard P fit) (by norm_num : (0:ℝ)≤4)).trans
    apply le_trans _ cc;rw [sum_div];apply sum_le_sum;intro x _
    have good : 0≤1-successAt M x P := by unfold successAt;split <;> norm_num
    change u x*(1-successAt M x P)/4≤p x*(1-successAt M x P)
    linarith [mul_le_mul_of_nonneg_right (dom x) good,show u x/4*(1-successAt M x P)=u x*(1-successAt M x P)/4 by ring]
  refine ⟨p,pp,pn,one j v (fun x => ?_) first,one k w (fun x => ?_) second⟩ <;>
    dsimp [p] <;> linarith [vp x,wp x,show 0≤(Fintype.card X:ℝ)⁻¹ by positivity]

theorem single_rate (M : Model X Q Z) (norm : ∑x,M.mass x=1) (t : ℝ) :
    rate M t≤-Real.log (curve M t 1) := by
  let f (n : ℕ) := -Real.log (curve M t n)/n
  have bound : BddBelow (f '' Set.Ici 1) := by
    refine ⟨0,?_⟩;rintro u ⟨n,_,rfl⟩
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos (c_bounds M norm _ _).1 (c_bounds M norm _ _).2)) (Nat.cast_nonneg _)
  have le := csInf_le bound (show f 1∈f '' Set.Ici 1 from ⟨1,by simp,rfl⟩)
  simpa [f,rate] using le

theorem block_shadow (M : Model X Q Z) {r : ℕ} (rp : 0<r) (p : (Fin r→X)→ℝ) (pp : ∀x,0<p x)
    (pn : ∑x,p x=1) {t : ℝ} (tp : 0≤t) (one : 0<Ew M t 1) :
    let U := reweight (copies M (Fin r)) p (fun x => (pp x).le)
    0<curve U (t*r) 1 → (r:ℝ)*worstRate M t≤rate U (t*r) := by
  classical
  intro U ok
  let m := univ.inf' (univ_nonempty : (univ:Finset (Fin r→X)).Nonempty) p
  obtain ⟨x,_,e⟩ := exists_mem_eq_inf' (univ_nonempty : (univ:Finset (Fin r→X)).Nonempty) p
  have mp : 0<m := by change 0<univ.inf' _ p;rw [e];exact pp x
  have fl (y) : m≤p y := inf'_le _ (mem_univ y)
  have tr : 0≤t*r := mul_nonneg tp (Nat.cast_nonneg _)
  have kt : Tendsto (fun k : ℕ => k*r) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k rp) tendsto_id
  have L := ((worst_failure_limit M tp one).comp kt).const_mul (r:ℝ)
  have R := (cert_limit U pn tr ok).add (tendsto_const_div_atTop_nhds_zero_nat (-Real.log m))
  simp only [add_zero] at R
  apply le_of_tendsto_of_tendsto L R
  filter_upwards [eventually_gt_atTop 0] with k kp
  have pow := positive U tr ok k kp
  have h := padded M (k:=k) (r:=r) (n:=k*r) le_rfl (Classical.choice ‹Nonempty X›) p pp pn mp.le fl
    (cap:=⌊t*(k*r:ℕ)⌋₊) (b:=⌊(t*r)*k⌋₊) (by push_cast;rw [mul_right_comm t (r:ℝ) (k:ℝ),mul_assoc])
  change m*curve U (t*r) k≤Ew M t (k*r) at h
  have log := Real.log_le_log (mul_pos mp pow) h
  rw [Real.log_mul mp.ne' pow.ne'] at log
  change (r:ℝ)*(-Real.log (Ew M t (k*r))/(k*r:ℕ))≤-Real.log (curve U (t*r) k)/k+ -Real.log m/k
  rw [Nat.cast_mul,←add_div]
  have rr := Nat.cast_pos (α:=ℝ).mpr rp
  have kr := Nat.cast_pos (α:=ℝ).mpr kp
  have cancel (v : ℝ) : (r:ℝ)*(v/((k:ℝ)*r))=v/k := by field_simp
  rw [cancel];exact div_le_div_of_nonneg_right (by linarith) kr.le
#print axioms block_shadow
end QueryDiscount.Cert
