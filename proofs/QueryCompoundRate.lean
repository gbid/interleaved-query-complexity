import QueryCompoundBiased
namespace QueryDiscount.Faces
open Finset Filter
open scoped BigOperators Topology

abbrev Raw (n : ℕ) := Fin n → Option Bool
def rawProbe {n} (q : Queries n) (x : Raw n) := decide (x q.1=some q.2)
def sourceWord {n} (s : Bool) (u : Data n) : Raw n := fun i => if u i then some s else none

theorem same_source {n} (s : Bool) (u : Data n) (T : Solver n) :
    T.output rawProbe (sourceWord s u)=T.output (test s) u ∧
    T.depth rawProbe (sourceWord s u)=T.depth (test s) u := by
  induction T with
  | leaf => simp [Tree.depth, Tree.output]
  | ask j a b ia ib =>
    have e : rawProbe j (sourceWord s u)=test s j u := by
      cases h : u j.1 <;> cases s <;> cases g : j.2 <;> simp [rawProbe,sourceWord,test,h,g]
    simp only [Tree.output,Tree.depth,e];split <;> simp_all

noncomputable def coinFlip {n} (P C : List (Fin n)) : Lottery (Queries n) (Data n) :=
  ⟨Bool, univ,fun _ => 1/2,fun _ => by norm_num,by norm_num, pilot P C⟩

noncomputable def scorePair {n} (r : ℝ) (A : Lottery (Queries n) (Data n)) :=
  max (A.mean (fun T => badWeight r false T univ)) (A.mean (fun T => badWeight r true T univ))

def possible (r : ℝ) (n b : ℕ) : Set ℝ := {z | ∃A : Lottery (Queries n) (Data n),
  (∀i∈A.coins,∀x,(A.policy i).depth rawProbe x≤b) ∧ scorePair r A=z}

noncomputable def compoundErr (r : ℝ) (n b : ℕ) := sInf (possible r n b)

theorem one_known {n} (s : Bool) : ∃ T : Solver n,
    (∀x,T.depth rawProbe x=n) ∧ ∀u,T.output rawProbe (sourceWord s u)=u := by
  let C := List.finRange n
  refine ⟨pilot [] C s,fun x => ?_,fun u => ?_⟩
  · simpa [C] using pilot_cap rawProbe x [] C s
  · rw [(same_source s u _).1]
    exact pilot_correct s s u [] C (fun i => Or.inr (List.mem_finRange i)) (Or.inr rfl)

theorem compound_bounds {n m : ℕ} (hm : m<n) (r : ℝ) (rp : 0≤r) (rh : r≤1) :
    min r (1-r)*(1-r)^m/2≤compoundErr r n (n+m) ∧ compoundErr r n (n+m)≤(1-r)^m/2 := by
  classical
  let all := List.finRange n
  let P := all.take m
  let C := all.drop m
  have pl : P.length=m := by simp [P,all,hm.le]
  have pc : P.toFinset.card=m := by have nd : P.Nodup := (List.nodup_finRange n).take; rw [List.toFinset_card_of_nodup nd,pl]
  have cl : C.length=n-m := by simp [C,all]
  have cover (i) : i∈P ∨ i∈C := by
    have h : i∈P++C := by simp [P,C,all]
    exact List.mem_append.mp h
  let A := coinFlip P C
  have achievable : scorePair r A∈possible r n (n+m) := by
    refine ⟨A,?_,rfl⟩;intro i _ x
    change Bool at i
    change (pilot P C i).depth rawProbe x≤n+m
    rw [pilot_cap,pl,cl];omega
  have lower (z) (hz : z∈possible r n (n+m)) : min r (1-r)*(1-r)^m/2≤z := by
    obtain ⟨G,cap,rfl⟩ := hz
    apply biased_lottery hm r rp rh G
    intro i hi s u
    rw [←(same_source s u _).2]
    exact cap i hi _
  refine ⟨le_csInf ⟨_,achievable⟩ lower,(csInf_le ⟨_,lower⟩ achievable).trans ?_⟩
  have bound (s) : A.mean (fun T => badWeight r s T univ) ≤ (1-r)^m/2 := by
    have h := biased_pilot r rp rh s P C cover
    rw [pc] at h
    simp [A,coinFlip,Lottery.mean];linarith
  exact max_le (bound _) (bound _)

theorem log_rate (r t : ℝ) (rp : 0<r) (rh : r<1) (lo : 1≤t) (hi : t<2) :
    Tendsto (fun n : ℕ => Real.log (compoundErr r n ⌊t*n⌋₊)/n) atTop (𝓝 ((t-1)*Real.log (1-r))) := by
  let w := t-1
  let M (n : ℕ) := ⌊w*n⌋₊
  have wn : 0≤w := by dsimp [w];linarith
  have wh : w<1 := by dsimp [w];linarith
  have rr : 0<1-r := by linarith
  have ratio : Tendsto (fun n : ℕ => (M n:ℝ)/n) atTop (𝓝 w) := by
    obtain z|wp := wn.eq_or_lt
    · simp [M,←z]
    · have h := (tendsto_nat_floor_div_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop wp)).mul_const w
      simp only [one_mul] at h
      apply h.congr';filter_upwards [eventually_gt_atTop 0] with n hn
      change (M n:ℝ)/(w*n)*w=M n/n;field_simp [wp.ne',(Nat.cast_pos (α:=ℝ)).mpr hn|>.ne']
  have uu (c : ℝ) (cp : 0<c) :
      Tendsto (fun n : ℕ => Real.log (c*(1-r)^M n)/n) atTop (𝓝 (w*Real.log (1-r))) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (Real.log c)).add (ratio.mul_const (Real.log (1-r)))
    simp only [zero_add] at h
    apply h.congr;intro n
    rw [Real.log_mul cp.ne' (pow_pos rr _).ne',Real.log_pow]
    ring
  have bounds' (n : ℕ) (hn : 0<n) :
      (min r (1-r)/2)*(1-r)^M n ≤ compoundErr r n ⌊t*n⌋₊ ∧ compoundErr r n ⌊t*n⌋₊ ≤ (1/2)*(1-r)^M n := by
    have fp : 0≤w*n := mul_nonneg wn (Nat.cast_nonneg _)
    have mn : M n<n := (Nat.floor_lt fp).2 (by simpa using mul_lt_mul_of_pos_right wh (Nat.cast_pos.mpr hn))
    have cap : ⌊t*n⌋₊=n+M n := by rw [show t*n=w*n+n by dsimp [w];ring,Nat.floor_add_natCast fp];exact Nat.add_comm _ _
    rw [cap]
    obtain ⟨l,u⟩ := compound_bounds mn r rp.le rh.le
    constructor <;> linarith
  have cp : 0<min r (1-r)/2 := by positivity
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (uu _ cp) (uu _ (by norm_num : (0:ℝ)<1/2))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact div_le_div_of_nonneg_right (Real.log_le_log (mul_pos cp (pow_pos rr _)) (bounds' n hn).1) (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have positive := (mul_pos cp (pow_pos rr _)).trans_le (bounds' n hn).1
    exact div_le_div_of_nonneg_right (Real.log_le_log positive (bounds' n hn).2) (Nat.cast_nonneg _)

theorem root_rate (r t : ℝ) (rp : 0<r) (rh : r<1) (lo : 1≤t) (hi : t<2) :
    Tendsto (fun n : ℕ => compoundErr r n ⌊t*n⌋₊ ^ (1/(n:ℝ))) atTop (𝓝 ((1-r)^(t-1))) := by
  have rr : 0<1-r := by linarith
  rw [Real.rpow_def_of_pos rr,mul_comm (Real.log (1-r))]
  apply (Real.continuous_exp.continuousAt.tendsto.comp (log_rate r t rp rh lo hi)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let w := t-1
  let m := ⌊w*n⌋₊
  have fp : 0≤w*n := mul_nonneg (sub_nonneg.mpr lo) (Nat.cast_nonneg _)
  have wh : w<1 := by dsimp [w];linarith
  have mn : m<n := (Nat.floor_lt fp).2 (by simpa using mul_lt_mul_of_pos_right wh (Nat.cast_pos.mpr hn))
  have cap : ⌊t*n⌋₊=n+m := by rw [show t*n=w*n+n by dsimp [w];ring,Nat.floor_add_natCast fp];exact Nat.add_comm _ _
  have ep : 0<compoundErr r n ⌊t*n⌋₊ := by
    rw [cap]
    exact (by positivity : 0<min r (1-r)*(1-r)^m/2).trans_le (compound_bounds mn r rp.le rh.le).1
  rw [Real.rpow_def_of_pos ep]
  change Real.exp (Real.log _ / n)=_
  congr 1;ring

#print axioms root_rate
#print axioms one_known
#print axioms compound_bounds
#print axioms log_rate
end QueryDiscount.Faces
