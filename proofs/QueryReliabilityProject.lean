import QueryReliabilityGame
namespace QueryDiscount.Cert
open Finset
open scoped BigOperators
variable {X Y Q R Z W : Type}
def project (ask : Q→Bool⊕R) (out : Z→W) : Tree Q Z→Tree R W
  | .leaf z => .leaf (out z)
  | .ask q a b => match ask q with
    | .inl bit => if bit then project ask out a else project ask out b
    | .inr r => .ask r (project ask out a) (project ask out b)
theorem project_ok (T : Tree Q Z) (ask : Q→Bool⊕R) (out : Z→W) (u : Q→X→Bool) (v : R→Y→Bool)
    (x : X) (y : Y) (resp : ∀q,(ask q).elim id (fun r => v r y)=u q x) :
    (project ask out T).output v y=out (T.output u x) ∧ (project ask out T).depth v y≤T.depth u x := by
  induction T with
  | leaf z => exact ⟨rfl,le_rfl⟩
  | ask q a b ia ib =>
    have eq := resp q
    cases e : ask q with
    | inl bit =>
      have reply : u q x=bit := by simpa only [e,Sum.elim_inl,id_eq] using eq.symm
      cases bit with
      | false =>
        simp only [project,e,Bool.false_eq_true,ite_false,Tree.output,Tree.depth,reply]
        exact ⟨ib.1,ib.2.trans (Nat.le_succ _)⟩
      | true =>
        simp only [project,e,ite_true,Tree.output,Tree.depth,reply]
        exact ⟨ia.1,ia.2.trans (Nat.le_succ _)⟩
    | inr r =>
      simp [e] at eq
      cases w : v r y <;> simp [project,e,Tree.output,Tree.depth,←eq,w,ia,ib]

variable [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
theorem weighted_game (M : Model X Q Z) (cap : ℕ) {Y : Type} [Fintype Y]
    (p : Y→ℝ) (pp : ∀y,0≤p y) (pn : ∑y,p y=1) (pad : Y→X) {a : ℝ}
    (hard : ∀T : Tree Q Z,(∀x,T.depth M.test x≤cap) → a≤∑y,p y*(1-successAt M (pad y) T)) :
    a≤err M cap := by
  have up : sSup (guaranteedBudget M cap)≤1-a := by
    apply csSup_le ⟨_,budget_nonempty _ _⟩;rintro u ⟨A,bd,h⟩
    have low : u≤∑y,p y*(A.mean (successAt M (pad y))) := by
      calc
        _ = ∑y,p y*u := by rw [←sum_mul,pn,one_mul]
        _ ≤ _ := sum_le_sum (fun y _ => mul_le_mul_of_nonneg_left (h _) (pp y))
    have swap : (∑y,p y*A.mean (successAt M (pad y)))=A.mean (fun T => ∑y,p y*successAt M (pad y) T) := by
      unfold Lottery.mean;simp_rw [mul_sum];rw [sum_comm]
      apply sum_congr rfl;intro r _;apply sum_congr rfl;intro y _;ring
    rw [swap] at low
    apply low.trans
    have hi := A.mono (fun T => ∑y,p y*successAt M (pad y) T) (fun _ => 1-a) (by
      intro r hr
      have le := hard (A.policy r) (bd r hr);simp_rw [mul_sub,mul_one,sum_sub_distrib,pn] at le
      exact show (∑y,p y*successAt M (pad y) (A.policy r))≤1-a by linarith)
    exact hi.trans_eq (A.mean_const _)
  unfold err;linarith
def idx {k r n : ℕ} (size : k*r≤n) (j : Fin k) (i : Fin r) : Fin n := (finProdFinEquiv (j,i)).castLE size
def word {k r n : ℕ} (v : Fin k→Fin r→X) (fill : X) (i : Fin n) : X :=
  if h : i.val<k*r then let p := finProdFinEquiv.symm (⟨i.val,h⟩ : Fin (k*r));v p.1 p.2 else fill
theorem word_idx {k r n : ℕ} (size : k*r≤n) (v : Fin k→Fin r→X) (fill : X) (j i) :
    word v fill (idx size j i)=v j i := by
  have h : (idx size j i).val<k*r := (finProdFinEquiv (j,i)).isLt
  rw [word,dif_pos h]
  change v (finProdFinEquiv.symm (finProdFinEquiv (j,i))).1 (finProdFinEquiv.symm (finProdFinEquiv (j,i))).2=v j i
  rw [Equiv.symm_apply_apply]
def instr (M : Model X Q Z) {k r n : ℕ} (fill : X) (a : Fin n×Q) : Bool⊕(Fin k×(Fin r×Q)) :=
  if h : a.1.val<k*r then
    let j := finProdFinEquiv.symm (⟨a.1.val,h⟩ : Fin (k*r))
    .inr (j.1,j.2,a.2)
  else .inl (M.test a.2 fill)
theorem padded (M : Model X Q Z) {k r n : ℕ} (size : k*r≤n) (fill : X)
    (p : (Fin r→X)→ℝ) (pp : ∀x,0<p x) (pn : ∑x,p x=1) {m : ℝ} (mp : 0≤m) (floor : ∀x,m≤p x)
    {b cap : ℕ} (caps : cap≤b) :
    let N := reweight (copies M (Fin r)) p (fun x => (pp x).le)
    m*C N k b≤err (copies M (Fin n)) cap := by
  let N := reweight (copies M (Fin r)) p (fun x => (pp x).le)
  let B := copies N (Fin k)
  let L := copies M (Fin n)
  let pad (v : Fin k→Fin r→X) := word (n:=n) v fill
  let prob (v : Fin k→Fin r→X) := ∏j,p (v j)
  have total : ∑v,prob v=1 := by dsimp [prob];rw [←Fintype.prod_sum];simp [pn]
  apply weighted_game L cap prob (fun _ => prod_nonneg (fun _ _ => (pp _).le)) total pad
  intro T lim
  let out (z : Fin n→Z) (j : Fin k) (i : Fin r) := z (idx size j i)
  let P := project (instr M (k:=k) (r:=r) fill) out T
  have sim (v) : P.output B.test v=out (T.output L.test (pad v)) ∧ P.depth B.test v≤T.depth L.test (pad v) := by
    apply project_ok;intro a;by_cases h : a.1.val<k*r
    · simp [instr,word,pad,L,B,N,copies,reweight,h]
    · simp [instr,word,pad,L,B,N,copies,reweight,h]
  let S := fun _ : Fin k => (univ:Finset (Fin r→X))
  have law : m*C N k b≤loss N S P :=
    physical_bound N mp floor pn P b S (fun v _ => (sim v).2.trans ((lim _).trans caps))
  rw [show loss N S P=_ from root_loss N pn P] at law
  have compare (v) : accepted B P v≥prob v*successAt L (pad v) T := by
    by_cases good : L.valid (pad v) (T.output L.test (pad v))=true
    · have orig : ∀i,M.valid (pad v i) (T.output L.test (pad v) i)=true := by simpa only [L,copies,decide_eq_true_eq] using good
      have all (j i) : M.valid (v j i) ((out (T.output L.test (pad v))) j i)=true := by
        simpa [pad,out,word_idx] using orig (idx size j i)
      have valid : B.valid v (P.output B.test v)=true := by
        rw [(sim v).1]
        simpa only [B,N,copies,reweight,decide_eq_true_eq] using all
      rw [accepted,if_pos valid,successAt,if_pos good,mul_one];exact le_rfl
    · have pos : 0≤accepted B P v := by unfold accepted;split;exact B.nonneg _;exact le_rfl
      simpa [successAt,good] using pos
  have big := sum_le_sum (s:=univ) (fun v _ => compare v)
  simp only [successMass,blocks,Fintype.piFinset_univ] at law
  change _≤∑v,prob v*(1-successAt L (pad v) T)
  simp_rw [mul_sub,mul_one,sum_sub_distrib,total];linarith
#print axioms padded
end QueryDiscount.Cert
