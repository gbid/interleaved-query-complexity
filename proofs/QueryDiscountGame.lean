import QueryExponentLimit
import QueryGame
namespace QueryDiscount
open Finset
open scoped BigOperators
variable {X Q Z : Type}
def discountedAt (M : Model X Q Z) (h : ℝ) (x : X) (T : Tree Q Z) : ℝ :=
  if M.valid x (T.output M.test x) then h^T.depth M.test x else 0

def guaranteedDiscount (M : Model X Q Z) (h : ℝ) : Set ℝ :=
  {u | ∃ A : Lottery Q Z,∀ x,u≤A.mean (discountedAt M h x)}

theorem aggregate_discount (M : Model X Q Z) (h : ℝ) (U : Finset X) (A : Lottery Q Z) :
    A.mean (score M h U) = ∑ x ∈ U,M.mass x * A.mean (discountedAt M h x) := by
  unfold Lottery.mean score;simp_rw [mul_sum];rw [sum_comm]
  apply sum_congr rfl;intro x _;apply sum_congr rfl;intro r _
  unfold discountedAt;split <;> ring

variable [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
theorem discounted_game_full (M : Model X Q Z) {h : ℝ} (p : 0≤h) (small : h≤1) :
    ∃ (L : ℝ) (A : Lottery Q Z) (μ : X → ℝ) (mpos : ∀x,0≤μ x),
      0≤L ∧ L=sSup (guaranteedDiscount M h) ∧ (∀x,L≤A.mean (discountedAt M h x)) ∧
      ∑x,μ x=1 ∧ (∀ T : Tree Q Z,score (reweight M μ mpos) h univ T ≤ L) ∧
      ∃ w ∈ stdSimplex ℝ {T : Tree Q Z // T ∈ catalogue Q Z (Fintype.card X)},
        ∀ x,L ≤ ∑ j,w j * discountedAt M h x j.val := by
  classical
  let S := catalogue Q Z (Fintype.card X)
  let I := {T : Tree Q Z // T ∈ S}
  letI : Nonempty I := ⟨⟨_,leaf_mem (Classical.choice ‹Nonempty Z›) _⟩⟩
  let c (x : X) (i : I) := discountedAt M h x i.val
  obtain ⟨μ,hm,w,hw,L,lb,ub⟩ := finite_game c
  let A : Lottery Q Z := ⟨I,univ,w,hw.1,hw.2,Subtype.val⟩
  have above (x : X) : L≤A.mean (discountedAt M h x) := ub x
  let N := reweight M μ hm.1
  have bound (T : Tree Q Z) : score N h univ T ≤ L := by
    obtain ⟨B,hb,reduce⟩ := reduce_tree M T (univ:Finset X)
    apply le_trans _ (lb ⟨B,by simpa using hb⟩)
    apply sum_le_sum;intro x hx
    rcases reduce x hx with ⟨eq,le⟩
    change (if M.valid x (T.output M.test x) then μ x*h^(T.depth M.test x) else 0) ≤ μ x*discountedAt M h x B
    unfold discountedAt;rw [eq];split
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p small le) (hm.1 x)
    · simp
  have singleton_mem : L ∈ guaranteedDiscount M h := ⟨A,above⟩
  have top (b : ℝ) (mem : b ∈ guaranteedDiscount M h) : b ≤ L := by
    obtain ⟨P,ob⟩ := mem
    calc
      b = (∑x,μ x)*b := by rw [hm.2,one_mul]
      _ ≤ ∑x,μ x*P.mean (discountedAt M h x) := by
        rw [sum_mul];exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ob x) (hm.1 x))
      _ = P.mean (score N h univ) := (aggregate_discount N h _ _).symm
      _ ≤ P.mean (fun _ => L) := P.mono _ _ (fun r _ => bound _)
      _ = L := P.mean_const _
  have non : 0≤L := by
    let B : Tree Q Z := .leaf (Classical.choice ‹Nonempty Z›)
    apply le_trans _ (bound B);apply sum_nonneg;intro x _
    simp only [B,Tree.depth,pow_zero,mul_one];split <;> simp [Model.nonneg]
  exact ⟨L,A,μ,hm.1,non,le_antisymm (le_csSup ⟨L,top⟩ singleton_mem) (csSup_le ⟨L,singleton_mem⟩ top),above,hm.2,bound,w,hw,ub⟩

theorem discounted_game (M : Model X Q Z) {h : ℝ} (p : 0≤h) (small : h≤1) :
    ∃ (L : ℝ) (A : Lottery Q Z) (μ : X → ℝ) (mpos : ∀x,0≤μ x),
      0≤L ∧ L=sSup (guaranteedDiscount M h) ∧ (∀x,L≤A.mean (discountedAt M h x)) ∧
      ∑x,μ x=1 ∧ ∀ T : Tree Q Z,score (reweight M μ mpos) h univ T ≤ L := by
  obtain ⟨L,A,μ,mp,lp,eq,above,norm,hard,_⟩ := discounted_game_full M p small
  exact ⟨L,A,μ,mp,lp,eq,above,norm,hard⟩

theorem separate_at (M : Model X Q Z) (h : ℝ) (n : ℕ) (T : Fin n→Tree Q Z) (x : Fin n→X) :
    discountedAt (copies M (Fin n)) h x (separate n T) = ∏i,discountedAt M h (x i) (T i) := by
  classical
  unfold discountedAt;rw [separate_output,separate_depth];simp only [copies,decide_eq_true_eq]
  by_cases good : ∀i,M.valid (x i) ((T i).output M.test (x i))=true
  · simp [good,prod_pow_eq_pow_sum]
  · obtain ⟨i,hi⟩ := not_forall.mp good
    rw [if_neg good];exact (prod_eq_zero (mem_univ i) (if_neg hi)).symm

theorem adversarial_tensor (M : Model X Q Z) {h : ℝ} (p : 0≤h) (small : h≤1) (n : ℕ) :
    sSup (guaranteedDiscount (copies M (Fin n)) h) = (sSup (guaranteedDiscount M h))^n := by
  classical
  obtain ⟨L,A,μ,mp,lp,eq,above,norm,hard⟩ := discounted_game M p small
  rw [←eq]
  let N := reweight M μ mp
  let U := blocks (univ:Finset X) n
  let D : Lottery (Fin n×Q) (Fin n→Z) := {
    Coin := Fin n→A.Coin,coins := blocks A.coins n,prob := fun r => ∏ i,A.prob (r i),
    nonneg := fun r => prod_nonneg (fun _ _ => A.nonneg _),
    normalized := by
      change ∑ r ∈ Fintype.piFinset (fun _ : Fin n => A.coins),∏ i,A.prob (r i) = 1
      rw [←prod_univ_sum];simp [A.normalized]
    policy := fun r => separate n (fun i => A.policy (r i)) }
  have att : L^n ∈ guaranteedDiscount (copies M (Fin n)) h := by
    refine ⟨D,?_⟩;intro x
    calc
      L^n = ∏_i : Fin n,L := by simp
      _ ≤ ∏i,A.mean (discountedAt M h (x i)) := prod_le_prod₀ (fun _ _ => lp) (fun _ _ => above _)
      _ = D.mean (discountedAt (copies M (Fin n)) h x) := by
        unfold Lottery.mean;rw [prod_univ_sum];dsimp [D,blocks]
        apply sum_congr rfl;intro r _;rw [separate_at,prod_mul_distrib]
  have opt : value N h univ ≤ L := by apply sup'_le _ _;exact fun T _ => hard T
  have norm' : ∑x∈U,(copies N (Fin n)).mass x = 1 := by
    change (∑x∈Fintype.piFinset (fun _ : Fin n => (univ:Finset X)),∏i,μ (x i))=1
    rw [←prod_univ_sum];simp [norm]
  have top (b : ℝ) (hb : b∈guaranteedDiscount (copies M (Fin n)) h) : b≤L^n := by
    obtain ⟨P,ob⟩ := hb
    have cap (T : Tree (Fin n×Q) (Fin n→Z)) : score (copies N (Fin n)) h U T ≤ L^n := by
      apply (tensor_bound N p small T (fun _ : Fin n => (univ:Finset X))).trans
      simpa using pow_le_pow_left₀ (value_nonneg N h univ) opt n
    calc
      b = (∑x∈U,(copies N (Fin n)).mass x)*b := by rw [norm',one_mul]
      _ ≤ ∑x∈U,(copies N (Fin n)).mass x*P.mean (discountedAt (copies M (Fin n)) h x) := by
        rw [sum_mul];exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ob x) ((copies N (Fin n)).nonneg x))
      _ = P.mean (score (copies N (Fin n)) h U) := (aggregate_discount _ _ _ _).symm
      _ ≤ P.mean (fun _ => L^n) := P.mono _ _ (fun _ _ => cap _)
      _ = _ := P.mean_const _
  exact le_antisymm (csSup_le ⟨_,att⟩ top) (le_csSup ⟨_,top⟩ att)
#print axioms adversarial_tensor
end QueryDiscount
