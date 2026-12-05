import QueryPlantUpper
namespace QueryDiscount.Plant
open Finset Filter
open scoped BigOperators Topology
noncomputable def prior (p : X→ℝ) (nn : ∀x,0≤p x) := reweight model p nn
theorem physical_price (p : X→ℝ) (nn : ∀x,0≤p x) (norm : ∑x,p x=1)
    {t s : ℝ} (tp : 0≤t) (sp : 0≤s) (r : R) (n : ℕ) :
    1-bestSuccess (prior p nn) t n≤(Real.exp (-s*t)*(∑x,p x*Real.exp (s*((order r).depth test x:ℝ))))^n := by
  classical
  let M := prior p nn
  let L := copies M (Fin n)
  let b := ⌊t*n⌋₊
  let T := program (fun _ : Fin n => r) b
  let d x : ℝ := (order r).depth test x
  let P (x : Fin n→X) := ∏i,p (x i)
  have total : ∑x,P x=1 := by unfold P;rw [←Fintype.prod_sum];simp [norm]
  have term (x : Fin n→X) : P x≤accepted L T x +
      Real.exp (-s*t)^n*∏i,(p (x i)*Real.exp (s*d (x i))) := by
    have xp : 0≤P x := prod_nonneg (fun i _ => nn _)
    have ap : 0≤accepted L T x := by unfold accepted;split;exact L.nonneg _;exact le_rfl
    by_cases cap : (∑i,(order r).depth test (x i))≤b
    · have h := exec_good (fun _ => r) x b cap
      have valid : L.valid x (T.output L.test x)=true := by
        change (copies model (Fin n)).valid x ((program (fun _ => r) b).output (copies model (Fin n)).test x)=true
        unfold successAt at h;split at h <;> simp_all
      rw [accepted,if_pos valid];change P x≤P x+_
      apply le_add_of_nonneg_right;exact mul_nonneg (by positivity) (prod_nonneg (fun i _ => mul_nonneg (nn _) (Real.exp_nonneg _)))
    · have h : t*n<∑i,d (x i) := by
        by_contra! no
        apply cap;apply Nat.le_floor;simpa [d] using no
      have e : 0≤(n:ℝ)*(-s*t)+∑i,s*d (x i) := by rw [←mul_sum];nlinarith [mul_nonneg sp (sub_nonneg.mpr h.le)]
      apply le_trans _ (le_add_of_nonneg_left ap)
      rw [prod_mul_distrib,mul_left_comm,←Real.exp_nat_mul,←Real.exp_sum,←Real.exp_add]
      exact le_mul_of_one_le_right xp (Real.one_le_exp e)
  have sum := sum_le_sum (s:=univ) (fun x _ => term x)
  rw [total,sum_add_distrib,←mul_sum,←Fintype.prod_sum (fun _ : Fin n => fun x : X => p x*Real.exp (s*d x))] at sum
  simp only [prod_const,card_univ,Fintype.card_fin,←mul_pow] at sum
  have mem : (∑x,accepted L T x)∈achievable M t n := by
    refine ⟨T,fun x => (Nat.cast_le.mpr (cut_depth _ _ _ _ _)).trans (Nat.floor_le (mul_nonneg tp (Nat.cast_nonneg _))),?_⟩
    simp [successMass,blocks,L]
  have l := le_csSup (upper_one M norm t n) mem
  change _≤(Real.exp (-s*t)*(∑x,p x*Real.exp (s*d x)))^n;unfold bestSuccess;linarith
theorem iid_strict_price (p : X→ℝ) (nn : ∀x,0≤p x) (norm : ∑x,p x=1) (out : ∃x,0<p x ∧ critical x=false)
    {t s : ℝ} (tp : 0≤t) (sp : 0<s) : ∃ρ : ℝ,0≤ρ ∧ ρ<Real.exp (-s*t)*hardMoment s ∧
    ∀n,1-bestSuccess (prior p nn) t n≤ρ^n := by
  let a (r : R) := ∑ x,p x*Real.exp (s*((order r).depth test x:ℝ))
  have gap := prior_gap p nn norm out sp
  have sum : (∑r,a r)/8=(∑x,p x*moment x s) := by
    unfold a moment;rw [sum_comm,sum_div];apply sum_congr rfl;intro x _;rw [←mul_sum];ring
  obtain ⟨r,rr⟩ : ∃r,a r<hardMoment s := by
    by_contra! no
    have row := sum_le_sum (s:=univ) (fun r _ => no r)
    simp [R] at row;linarith
  refine ⟨Real.exp (-s*t)*a r,mul_nonneg (Real.exp_nonneg _) (sum_nonneg (fun x _ => mul_nonneg (nn _) (Real.exp_nonneg _))),
    mul_lt_mul_of_pos_left rr (Real.exp_pos _),physical_price p nn norm tp sp.le r⟩
theorem iid_face (p : X→ℝ) (nn : ∀x,0≤p x) (norm : ∑x,p x=1) (face : ∀x,0<p x→critical x=true)
    {t : ℝ} (tp : 0≤t) (n : ℕ) : bestSuccess (prior p nn) t n=1 := by
  classical
  let M := prior p nn
  let T : Tree (P n) (Fin n→Bool) := .leaf (fun _ => true)
  let L := copies M (Fin n)
  have exact' (x : Fin n→X) : accepted L T x=L.mass x := by
    by_cases vp : 0<L.mass x
    · have all (i) : 0<p (x i) := by
        by_contra! no;have z := le_antisymm no (nn _)
        have eq : L.mass x=0 := prod_eq_zero (mem_univ i) z
        linarith
      have g : L.valid x (T.output L.test x)=true := by
        simp [L,M,prior,reweight,copies,model,T,Tree.output,fun i => critical_true (x i) (face _ (all i))]
      simp [accepted,g]
    · have eq := le_antisymm (le_of_not_gt vp) (L.nonneg x);unfold accepted;split <;> simp [eq]
  have total : (∑x,L.mass x)=1 := by change (∑x : Fin n→X,∏i,p (x i))=1;rw [←Fintype.prod_sum];simp [norm]
  have mem : (1:ℝ)∈achievable M t n := by
    refine ⟨T,fun _ => by simp [T,Tree.depth,mul_nonneg tp (Nat.cast_nonneg n)],?_⟩
    change successMass L (blocks univ n) T=1;simp [successMass,blocks,exact',total]
  have non := (Cert.sandwich M (m:=0) le_rfl nn norm tp n).1
  exact le_antisymm (by linarith) (le_csSup (upper_one M norm t n) mem)
#print axioms iid_strict_price
#print axioms iid_face
end QueryDiscount.Plant
