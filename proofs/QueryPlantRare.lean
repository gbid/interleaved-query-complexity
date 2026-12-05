import QueryPlantPhases
namespace QueryDiscount.Plant
open Finset Filter
open scoped BigOperators Topology
def optimistic {n} (s : Fin n→R) (b : ℕ) :=
  (separate n (fun i => order (s i))).cut (fun _ => true) b
theorem cutoff_cases {P Z A : Type} (probe : P→A→Bool) (z : Z) (k) (T : Tree P Z) (x : A) :
    (T.cut z k).output probe x=T.output probe x ∨ (T.cut z k).output probe x=z := by
  induction k generalizing T with
  | zero => cases T <;> simp [Tree.cut,Tree.output]
  | succ k ih => cases T with
    | leaf => simp [Tree.cut,Tree.output]
    | ask q a b => cases h : probe q x <;> simpa [Tree.cut,Tree.output,h] using (ih (if probe q x then a else b))
theorem fail_score {n} (x : Fin n→X) (b : ℕ) :
    fair (fun s : Fin n→R => 1-successAt (copies model (Fin n)) x (optimistic s b))≤
      if ∀i,answer (x i)=true then 0 else tail n b := by
  classical
  let L := copies model (Fin n)
  let C (s : Fin n→R) := separate n (fun i => order (s i))
  have ok s : (C s).output L.test x=fun i => answer (x i) :=
    (separate_output model n _ x).trans (funext fun i => order_valid _ _)
  have success (T : Tree (P n) (Fin n→Bool)) (yes : T.output L.test x=fun i => answer (x i)) :
      successAt L x T=1 := by
    have valid : L.valid x (T.output L.test x)=true := by rw [yes];simp [L,copies,model]
    simp [successAt,valid]
  split
  · rename_i all
    have same (s : Fin n→R) : successAt L x (optimistic s b)=1 := by
      apply success
      obtain h|h := cutoff_cases L.test (fun _ : Fin n => true) b (C s) x
      · exact h.trans (ok s)
      · exact h.trans (funext fun i => (all i).symm)
    change fair (fun s => 1-successAt L x (optimistic s b))≤0;simp [fair,same]
  · let e : Equiv.Perm (Fin n→R) := Equiv.piCongrRight (fun i => couple (x i))
    have point (s : Fin n→R) : 1-successAt L x (optimistic (e s) b) ≤ if b<∑i,template (s i) then (1:ℝ) else 0 := by
      split
      · unfold successAt;split <;> norm_num
      · rename_i h
        have fit : (C (e s)).depth L.test x≤b := by
          rw [show (C (e s)).depth L.test x=_ from separate_depth model n _ x]
          exact (sum_le_sum (fun i _ => table_dom (x i) (s i))).trans (le_of_not_gt h)
        have eq := cut_output L.test (fun _ => true) b _ x fit
        rw [success (optimistic (e s) b) (eq.trans (ok _)),sub_self]
    rw [←template_tail,←fair_equiv e (fun s => 1-successAt L x (optimistic s b))]
    exact div_le_div_of_nonneg_right (sum_le_sum (fun s _ => point s)) (Nat.cast_nonneg _)
theorem smooth_upper {δ : ℝ} (dp : 0<δ) (ds : δ<1) {t : ℝ} (tp : 0≤t) (n) :
    1-bestSuccess (prior (smooth δ) (fun x => (smooth_pos dp ds x).le)) t n ≤
      (1-(1-7*δ/16)^n)*tail n ⌊t*n⌋₊ := by
  classical
  let p := smooth δ
  let M := prior p (fun x => (smooth_pos dp ds x).le)
  let L := copies M (Fin n)
  let b := ⌊t*n⌋₊
  let W := tail n b
  let h (s : Fin n→R) (x : Fin n→X) := 1-successAt L x (optimistic s b)
  have wn : 0≤W := by unfold W tail;apply div_nonneg (sum_nonneg (fun _ _ => by split <;> norm_num)) (Nat.cast_nonneg _)
  have all : (∑x,L.mass x)=1 := by change (∑x : Fin n→X,∏i,p (x i))=1;rw [←Fintype.prod_sum];simp [p,smooth_norm]
  have neg_mass : (∑x : X,if answer x=false then p x else 0)=7*δ/16 := by
    have count : (univ.filter fun x : X => answer x=false).card=7 := by decide
    have no (x) (bad : answer x=false) : critical x=false := by
      cases z : critical x with
      | false => rfl
      | true => rw [critical_true x z] at bad;contradiction
    have eq (x) : (if answer x=false then p x else 0)=(if answer x=false then δ/16 else 0) := by
      by_cases fail : answer x=false <;> simp [p,smooth,fail,fun h => no x h]
    simp_rw [eq];simp [sum_ite,count];ring
  have pos_mass : (∑x : X,if answer x=true then p x else 0)=1-7*δ/16 := by
    have split (x) : (if answer x=true then p x else 0)+(if answer x=false then p x else 0)=p x := by cases answer x <;> simp
    have eq := sum_congr (s₁:=univ) rfl (fun x _ => split x);rw [sum_add_distrib,neg_mass,show (∑x,p x)=1 from smooth_norm δ] at eq;linarith
  have allpos : (∑x : Fin n→X,if ∀i,answer (x i)=true then L.mass x else 0)=(1-7*δ/16)^n := by
    calc
      _ = ∑x : Fin n→X,∏i,(if answer (x i)=true then p (x i) else 0) := by
        apply sum_congr rfl;intro x _;by_cases good : ∀i,answer (x i)=true
        · simp [good,L,M,copies,prior,reweight]
        · obtain ⟨i,no⟩ := not_forall.mp good;rw [if_neg good,prod_eq_zero (mem_univ i) (if_neg no)]
      _ = _ := by rw [←Fintype.prod_sum (fun _ : Fin n => fun x : X => if answer x=true then p x else 0)];simp [pos_mass]
  have one (s : Fin n→R) : 1-bestSuccess M t n≤∑x,L.mass x*h s x := by
    have mem : successMass L (blocks univ n) (optimistic s b)∈achievable M t n :=
      ⟨_,fun x => (Nat.cast_le.mpr (cut_depth _ _ _ _ _)).trans (Nat.floor_le (mul_nonneg tp (Nat.cast_nonneg _))),rfl⟩
    have val := le_csSup (upper_one M (smooth_norm δ) t n) mem
    unfold h;simp_rw [mul_sub,mul_one,sum_sub_distrib,all]
    apply sub_le_sub_left _ 1
    apply le_trans _ val
    simp only [successMass,blocks,Fintype.piFinset_univ]
    apply sum_le_sum;intro x _;unfold successAt accepted;split <;> simp
  let d : ℝ := Fintype.card (Fin n→R)
  have dp' : 0<d := by dsimp [d];positivity
  have avg := div_le_div_of_nonneg_right (sum_le_sum (s:=univ) (fun s _ => one s)) dp'.le
  have left : (∑_ : Fin n→R,(1-bestSuccess M t n))/d=1-bestSuccess M t n := by simp [d];field_simp
  rw [left,sum_comm,sum_div] at avg
  have point (x) : (∑s,L.mass x*h s x)/d≤L.mass x*W-(if ∀i,answer (x i)=true then L.mass x else 0)*W := by
    rw [←mul_sum,mul_div_assoc]
    have bound := mul_le_mul_of_nonneg_left (fail_score x b) (L.nonneg x)
    change _*fair (fun s => h s x)≤_ at bound
    by_cases good : ∀i,answer (x i)=true <;> simpa [fair,d,good,W] using bound
  have agg := avg.trans (sum_le_sum (fun x _ => point x))
  rw [sum_sub_distrib,←sum_mul,←sum_mul,all,allpos] at agg
  change _≤_*W;linarith [show (1-(1-7*δ/16)^n)*W=1*W-(1-7*δ/16)^n*W by ring]
#print axioms smooth_upper
end QueryDiscount.Plant
