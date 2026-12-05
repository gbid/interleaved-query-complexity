import QueryCertLimit
import QueryCertLoss
namespace QueryDiscount.Cert
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z I : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Z] [Nonempty Z]
abbrev Program (I Q Z : Type) := Tree (I×Q) (I→Z)
def fits (M : Model X Q Z) (S : Box X I) (T : Program I Q Z) (k : ℕ) :=
  ∀x∈Fintype.piFinset S,T.depth (copies M I).test x≤k

theorem decoder (M : Model X Q Z) (k) (S : Box X I) : ∃ T : Program I Q Z,fits M S T k ∧ loss M S T≤value M k S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨z,h⟩ := leaf_decoder M S;exact ⟨.leaf z,fun _ _ => le_rfl,h⟩
  | succ k ih =>
    rcases choice M k S with stop|⟨j,query⟩
    · obtain ⟨z,h⟩ := leaf_decoder M S;exact ⟨.leaf z,fun _ _ => Nat.zero_le _,h.trans_eq stop.symm⟩
    · obtain ⟨a,ca,la⟩ := ih (next M S j true)
      obtain ⟨b,cb,lb⟩ := ih (next M S j false)
      refine ⟨.ask j a b,?_,by rw [loss_ask,query];exact add_le_add la lb⟩
      intro x hx
      cases h : M.test j.2 (x j.1) with
      | false =>
        have m : x∈Fintype.piFinset (next M S j false) := by rw [child_box];exact mem_filter.mpr ⟨hx,h⟩
        simpa [Tree.depth,copies,h] using Nat.succ_le_succ (cb x m)
      | true =>
        have m : x∈Fintype.piFinset (next M S j true) := by rw [child_box];exact mem_filter.mpr ⟨hx,h⟩
        simpa [Tree.depth,copies,h] using Nat.succ_le_succ (ca x m)

theorem physical_bound (M : Model X Q Z) {m : ℝ} (mp : 0≤m) (floor : ∀x,m≤M.mass x)
    (norm : ∑x,M.mass x=1) (T : Program I Q Z) (k : ℕ) (S : Box X I) (cap : fits M S T k) :
    m*value M k S≤loss M S T := by
  induction T generalizing k S with
  | leaf z => exact (mul_le_mul_of_nonneg_left (base M k S) mp).trans (leaf_lower M S z mp floor norm)
  | ask j a b ia ib =>
    cases k with
    | zero =>
      have empty : Fintype.piFinset S=∅ := by
        apply eq_empty_iff_forall_notMem.mpr;intro x hx
        have h := cap x hx
        change (if (copies M I).test j x then a.depth (copies M I).test x else b.depth (copies M I).test x)+1≤0 at h
        omega
      have mass0 : mass M S=0 := by
        unfold mass localMass;rw [prod_univ_sum,empty,sum_empty]
      have c0 := (bounds M 0 S).2.trans_eq mass0
      have eq : loss M S (.ask j a b)=0 := by simp [loss,mass0,empty,score]
      rw [eq];exact mul_nonpos_of_nonneg_of_nonpos mp c0
    | succ k =>
      have yes : fits M (next M S j true) a k := by
        intro x hx;rw [child_box,mem_filter] at hx
        simpa [Tree.depth,copies,hx.2] using cap x hx.1
      have no : fits M (next M S j false) b k := by
        intro x hx;rw [child_box,mem_filter] at hx
        simpa [Tree.depth,copies,hx.2] using cap x hx.1
      have sum := add_le_add (ia k _ yes) (ib k _ no)
      rw [←mul_add,←loss_ask] at sum
      exact (mul_le_mul_of_nonneg_left (split M k S j) mp).trans sum

theorem root_loss (M : Model X Q Z) (norm : ∑x,M.mass x=1) {n : ℕ} (T : Program (Fin n) Q Z) :
    loss M (fun _ : Fin n => (univ:Finset X)) T=1-successMass (copies M (Fin n)) (blocks univ n) T := by
  simp [loss,mass,localMass,norm,score,successMass,accepted,blocks]
theorem sandwich (M : Model X Q Z) {m t : ℝ} (mp : 0≤m) (floor : ∀x,m≤M.mass x)
    (norm : ∑x,M.mass x=1) (tp : 0≤t) (n : ℕ) :
    m*curve M t n≤1-bestSuccess M t n ∧ 1-bestSuccess M t n≤curve M t n := by
  let S := fun _ : Fin n => (univ:Finset X)
  let k := ⌊t*n⌋₊
  obtain ⟨T,fit,d⟩ := decoder M k S
  have cap (x) : (T.depth (copies M (Fin n)).test x:ℝ)≤t*n :=
    (Nat.cast_le.mpr (fit x (by simp [S]))).trans (Nat.floor_le (by positivity))
  have mem : successMass (copies M (Fin n)) (blocks univ n) T∈achievable M t n := ⟨T,cap,rfl⟩
  rw [show loss M S T=_ from root_loss M norm T] at d
  have hi := le_csSup (upper_one M norm t n) mem
  have lo : bestSuccess M t n≤1-m*curve M t n := by
    apply csSup_le (achieved_nonempty M (Classical.choice ‹Nonempty Z›) tp n)
    rintro u ⟨P,b,rfl⟩
    have no := physical_bound M mp floor norm P k S (fun x _ => Nat.le_floor (b x))
    rw [show loss M S P=_ from root_loss M norm P] at no
    change m*curve M t n≤_ at no;linarith
  change _≤1-bestSuccess M t n ∧ 1-bestSuccess M t n≤value M k S
  dsimp [bestSuccess] at lo ⊢;constructor <;> linarith
#print axioms sandwich
end QueryDiscount.Cert
