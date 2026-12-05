import QueryReliability
import QueryAdversarialBudget
namespace QueryDiscount.Cert
open Finset
open scoped BigOperators
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
noncomputable def err (M : Model X Q Z) (k : ℕ) := 1-sSup (guaranteedBudget M k)
noncomputable def Ew (M : Model X Q Z) (t : ℝ) (n : ℕ) := err (copies M (Fin n)) ⌊t*n⌋₊
theorem err_bounds (M : Model X Q Z) (k : ℕ) : 0≤err M k ∧ err M k≤1 := by
  have lower := le_csSup (budget_ceiling M k) (budget_nonempty M k)
  have upper : sSup (guaranteedBudget M k)≤1 := by
    apply csSup_le ⟨_,budget_nonempty _ _⟩;rintro u ⟨A,_,good⟩
    let x := Classical.choice ‹Nonempty X›
    exact (good x).trans ((A.mono _ _ (by intro r _;unfold successAt;split <;> norm_num : ∀r∈A.coins,successAt M x (A.policy r)≤1)).trans_eq (A.mean_const 1))
  unfold err;constructor <;> linarith
theorem cut_mem (z : Z) (k : ℕ) (T : Tree Q Z) : T.cut z k∈catalogue Q Z k := by
  induction k generalizing T with
  | zero => cases T <;> apply leaf_mem
  | succ k ih =>
    cases T with
    | leaf w => exact leaf_mem _ _
    | ask q a b => exact ask_mem q (ih a) (ih b)
theorem finite_hard (M : Model X Q Z) (k : ℕ) :
    ∃p : X→ℝ,(∀x,0≤p x) ∧ (∑x,p x)=1 ∧ ∀T : Tree Q Z,(∀x,T.depth M.test x≤k) →
      err M k≤∑x,p x*(1-successAt M x T) := by
  classical
  let I := {T : Tree Q Z // T∈catalogue Q Z k}
  letI : Nonempty I := (cat_nonempty k).to_subtype
  let z := Classical.choice ‹Nonempty Z›
  let act (i : I) := i.val.cut z k
  let c (x : X) (i : I) := successAt M x (act i)
  obtain ⟨p,hp,w,hw,L,hard,player⟩ := finite_game c
  let A : Lottery Q Z := ⟨I,univ,w,hw.1,hw.2,act⟩
  have mem : L∈guaranteedBudget M k := ⟨A,fun _ _ x => cut_depth _ _ _ _ x,player⟩
  have top := le_csSup (budget_ceiling M k) mem
  refine ⟨p,hp.1,hp.2,?_⟩;intro T bd
  let i : I := ⟨T.cut z k,cut_mem z k T⟩
  have eq (x) : c x i=successAt M x T := by
    unfold c act successAt;rw [show i.val=T.cut z k from rfl,cut_output _ _ _ _ _ (cut_depth _ _ _ _ _),cut_output _ _ _ _ _ (bd x)]
  have l := hard i;simp_rw [eq] at l
  simp_rw [mul_sub,mul_one,sum_sub_distrib,hp.2];unfold err;linarith
theorem single_decoder (M : Model X Q Z) (norm : ∑x,M.mass x=1) (k : ℕ) :
    ∃P : Tree Q Z,(∀x,P.depth M.test x≤k) ∧ (∑x,M.mass x*(1-successAt M x P))≤C M 1 k := by
  classical
  let S := fun _ : Fin 1 => (univ:Finset X)
  obtain ⟨T,bd,h⟩ := decoder M k S
  let P := T.substitute Prod.snd (fun z => .leaf (z 0))
  let inc (x:X) := fun _ : Fin 1 => x
  have out (x) : P.output M.test x=(T.output (copies M (Fin 1)).test (inc x)) 0 :=
    substitute_output T _ _ _ _ _ _ (fun _ => rfl)
  have depth (x) : P.depth M.test x=T.depth (copies M (Fin 1)).test (inc x) := by
    simpa [P,Tree.depth] using substitute_depth T Prod.snd (fun z => .leaf (z 0)) (copies M (Fin 1)).test M.test (inc x) x (fun _ => rfl)
  refine ⟨P,fun x => (depth x).le.trans (bd _ (by simp [S])),?_⟩
  rw [show loss M S T=_ from root_loss M norm T] at h
  have local_eq (x) : accepted (copies M (Fin 1)) T (inc x)=M.mass x*successAt M x P := by
    simp [accepted,successAt,copies,out,inc,Fin.forall_fin_one]
  have eq : successMass (copies M (Fin 1)) (blocks univ 1) T=∑x,M.mass x*successAt M x P := by
    simp only [successMass,blocks,Fintype.piFinset_univ]
    rw [←Equiv.sum_comp (Equiv.funUnique (Fin 1) X).symm (accepted (copies M (Fin 1)) T)]
    exact sum_congr rfl (fun x _ => local_eq x)
  rw [eq] at h
  simp_rw [mul_sub,mul_one,sum_sub_distrib,norm];exact h
theorem smooth_hard (M : Model X Q Z) (k : ℕ) {δ : ℝ} (dp : 0<δ) (ds : δ<1) :
    ∃ (p : X→ℝ) (pp : ∀x,0<p x), (∑x,p x)=1 ∧
      (1-δ)*err M k≤C (reweight M p (fun x => (pp x).le)) 1 k := by
  obtain ⟨v,vp,vn,h⟩ := finite_hard M k
  let p x := (1-δ)*v x+δ/(Fintype.card X:ℝ)
  have cn : 0<(Fintype.card X:ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have pp x : 0<p x := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (vp x)) (div_pos dp cn)
  have norm : ∑x,p x=1 := by simp [p,sum_add_distrib,←mul_sum,vn];field_simp;ring
  let N := reweight M p (fun x => (pp x).le)
  obtain ⟨T,bd,cert⟩ := single_decoder N norm k
  refine ⟨p,pp,norm,(mul_le_mul_of_nonneg_left (h T bd) (by linarith)).trans (le_trans ?_ cert)⟩
  rw [mul_sum];apply sum_le_sum;intro x _
  have bad : 0≤1-successAt M x T := by unfold successAt;split <;> norm_num
  change _≤p x*(1-successAt M x T)
  dsimp [p];nlinarith [mul_nonneg (div_nonneg dp.le cn.le) bad]
#print axioms smooth_hard
end QueryDiscount.Cert
