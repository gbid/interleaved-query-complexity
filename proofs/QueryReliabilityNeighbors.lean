import QueryCertPhysical
import QueryAdversarialBudget
namespace QueryDiscount.Cert
open Finset
open scoped BigOperators
variable {X Q Z I : Type} [Fintype X] [DecidableEq X] [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Z] [Nonempty Z]
def reached (M : Model X Q Z) : Program I Q Z→Box X I→(I→X)→Box X I
  | .leaf _,S,_ => S
  | .ask j a b,S,x => if h : M.test j.2 (x j.1) then reached M a (next M S j true) x else reached M b (next M S j false) x
theorem self_mem (M : Model X Q Z) (T : Program I Q Z) (S : Box X I) (x : I→X)
    (hx : x∈Fintype.piFinset S) : x∈Fintype.piFinset (reached M T S x) := by
  induction T generalizing S with
  | leaf => exact hx
  | ask j a b ia ib =>
    cases h : M.test j.2 (x j.1) with
    | false =>
      simp only [reached,h,Bool.false_eq_true,dite_false]
      apply ib;rw [child_box];exact mem_filter.mpr ⟨hx,h⟩
    | true =>
      simp only [reached,h,dite_true]
      apply ia;rw [child_box];exact mem_filter.mpr ⟨hx,h⟩
theorem replay (M : Model X Q Z) (T : Program I Q Z) (S : Box X I) (x y : I→X)
    (h : y∈Fintype.piFinset (reached M T S x)) :
    y∈Fintype.piFinset S ∧ T.output (copies M I).test y=T.output (copies M I).test x := by
  induction T generalizing S with
  | leaf => exact ⟨h,rfl⟩
  | ask j a b ia ib =>
    cases e : M.test j.2 (x j.1) with
    | false =>
      simp only [reached,e,Bool.false_eq_true,dite_false] at h
      obtain ⟨m,eq⟩ := ib _ h;rw [child_box,mem_filter] at m
      exact ⟨m.1,by simpa only [Tree.output,copies,e,m.2,Bool.false_eq_true,ite_false] using eq⟩
    | true =>
      simp only [reached,e,dite_true] at h
      obtain ⟨m,eq⟩ := ia _ h;rw [child_box,mem_filter] at m
      exact ⟨m.1,by simpa only [Tree.output,copies,e,m.2,ite_true] using eq⟩
def neighbors (x : I→X) : Finset (I→X) := insert x (univ.biUnion fun i => (univ.erase (x i)).image (Function.update x i))
theorem card_neighbors (x : I→X) : (neighbors x).card≤1+Fintype.card I*(Fintype.card X-1) := by
  unfold neighbors
  have sum := card_biUnion_le (s:=(univ:Finset I)) (t:=fun i => (univ.erase (x i)).image (Function.update x i))
  have b := sum_le_sum (s:=(univ:Finset I)) (fun i _ => card_image_le (s:=univ.erase (x i)) (f:=Function.update x i))
  simp only [card_erase_of_mem (mem_univ _),card_univ,sum_const,nsmul_eq_mul] at b
  have ins := card_insert_le x (univ.biUnion fun i => (univ.erase (x i)).image (Function.update x i))
  exact ins.trans ((Nat.add_le_add_right (sum.trans b) 1).trans_eq (Nat.add_comm _ _))
noncomputable def uncertain (M : Model X Q Z) (x : I→X) (T : Program I Q Z) : ℝ := by
  classical exact if good M (reached M T (fun _ => univ) x) then 0 else 1
theorem neighbor_cover (M : Model X Q Z) (x : I→X) (T : Program I Q Z) :
    uncertain M x T≤∑y∈neighbors x,(1-successAt (copies M I) y T) := by
  classical
  let N := copies M I
  let S := reached M T (fun _ => univ) x
  have err (y) : 0≤1-successAt N y T := by unfold successAt;split <;> norm_num
  by_cases g : good M S
  · rw [uncertain,if_pos g];exact sum_nonneg (fun y _ => err y)
  · rw [uncertain,if_neg g]
    obtain ⟨i,hi⟩ := not_forall.mp g
    have wrong : ∃w∈S i,M.valid w (T.output N.test x i)≠true := by by_contra! h; exact hi ⟨_,h⟩
    obtain ⟨w,mem,wx⟩ := wrong
    let y := Function.update x i w
    have self := Fintype.mem_piFinset.mp (self_mem M T (fun _ => univ) x (by simp))
    have same : y∈Fintype.piFinset S := by
      apply Fintype.mem_piFinset.mpr;intro j;by_cases eq : j=i
      · subst j;simpa [y] using mem
      · simpa [y,eq] using self j
    have out := (replay M T (fun _ => univ) x y same).2
    have inv : ¬∀j,M.valid (y j) (T.output N.test y j)=true := by
      intro all;apply wx;have h := all i;rw [show T.output N.test y=T.output N.test x from out] at h
      simpa [y] using h
    have zero : successAt N y T=0 := by
      unfold successAt
      have fail : N.valid y (T.output N.test y)=false := by simpa only [N,copies,decide_eq_false_iff_not] using inv
      simp [fail]
    have near : y∈neighbors x := by
      by_cases eq : w=x i
      · simp [neighbors,y,eq]
      · apply mem_insert_of_mem;apply mem_biUnion.mpr
        exact ⟨i,mem_univ _,mem_image.mpr ⟨w,mem_erase.mpr ⟨eq,mem_univ _⟩,rfl⟩⟩
    have le := single_le_sum (f:=fun v => 1-successAt N v T) (fun v _ => err v) near
    simpa only [zero,sub_zero] using le

theorem private_neighbors (M : Model X Q Z) (A : Lottery (I×Q) (I→Z)) {e : ℝ} (ep : 0≤e)
    (risk : ∀y,A.mean (fun T => 1-successAt (copies M I) y T)≤e) (x : I→X) :
    A.mean (uncertain M x)≤(1+Fintype.card I*(Fintype.card X-1):ℕ)*e := by
  have le := A.mono (uncertain M x) (fun T => ∑y∈neighbors x,(1-successAt (copies M I) y T)) (fun r _ => neighbor_cover M x (A.policy r))
  have swap : A.mean (fun T => ∑y∈neighbors x,(1-successAt (copies M I) y T))=∑y∈neighbors x,A.mean (fun T => 1-successAt (copies M I) y T) := by
    unfold Lottery.mean;simp_rw [mul_sum];rw [sum_comm]
  rw [swap] at le
  have h := le.trans (sum_le_sum (fun y _ => risk y))
  simpa only [sum_const,nsmul_eq_mul] using h.trans (show (∑_y∈neighbors x,e)≤
    (1+Fintype.card I*(Fintype.card X-1):ℕ)*e by rw [sum_const,nsmul_eq_mul];exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_neighbors x) ep)
#print axioms private_neighbors
end QueryDiscount.Cert
