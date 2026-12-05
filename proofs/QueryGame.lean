import QueryMinimax
import QueryPrune

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

def globalExact (M : Model X Q Z) (T : Tree Q Z) := ∀ x,M.valid x (T.output M.test x) = true
def zeroLottery (M : Model X Q Z) (A : Lottery Q Z) := ∀ r ∈ A.coins,globalExact M (A.policy r)
def lasVegasBudgets (M : Model X Q Z) : Set ℝ :=
  {b | ∃ A : Lottery Q Z,zeroLottery M A ∧ ∀ x,A.mean (fun T => T.depth M.test x) ≤ b}

theorem optimal_game (M : Model X Q Z) (soluble : ∃ T,globalExact M T) :
    ∃ (L : ℝ) (A : Lottery Q Z) (v : X → ℝ),
      0 ≤ L ∧ L = sInf (lasVegasBudgets M) ∧ zeroLottery M A ∧
      (∀ x,A.mean (fun T => T.depth M.test x) ≤ L) ∧
      (∀ x,0 ≤ v x) ∧ ∑ x,v x = 1 ∧
      ∀ T,globalExact M T → L ≤ ∑ x,v x*T.depth M.test x := by
  classical
  let S := (catalogue Q Z (Fintype.card X)).filter (globalExact M)
  have reduce (T : Tree Q Z) (g : globalExact M T) :
      ∃ B ∈ S, ∀ x,B.depth M.test x ≤ T.depth M.test x := by
    obtain ⟨B,hb,h⟩ := reduce_tree M T (univ:Finset X)
    refine ⟨B,mem_filter.mpr ⟨by simpa using hb,fun x => ?_⟩,fun x => (h x (mem_univ _)).2⟩
    rw [(h x (mem_univ _)).1];exact g x
  obtain ⟨T,ht⟩ := soluble
  obtain ⟨B,hb,_⟩ := reduce T ht
  let I := {T : Tree Q Z // T ∈ S}
  letI : Nonempty I := ⟨⟨B,hb⟩⟩
  let c (i : I) (x : X) : ℝ := i.val.depth M.test x
  obtain ⟨u,hu,v,hv,L,hupp,hlow⟩ := finite_game c
  let A : Lottery Q Z := ⟨I,univ,u,hu.1,hu.2,Subtype.val⟩
  have good : zeroLottery M A := fun r _ => (mem_filter.mp r.property).2
  have ub (x : X) : A.mean (fun T => T.depth M.test x) ≤ L := hupp x
  have lb (T : Tree Q Z) (gt : globalExact M T) : L ≤ ∑ x,v x*T.depth M.test x := by
    obtain ⟨C,hc,h⟩ := reduce T gt
    apply (hlow ⟨C,hc⟩).trans
    exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (h x)) (hv.1 x))
  have mem : L ∈ lasVegasBudgets M := ⟨A,good,ub⟩
  have lower (b : ℝ) (h : b ∈ lasVegasBudgets M) : L ≤ b := by
    obtain ⟨D,g,bd⟩ := h
    calc
      L = D.mean (fun _ => L) := (D.mean_const _).symm
      _ ≤ D.mean (fun T => ∑ x,v x*T.depth M.test x) := D.mono _ _ (fun r hr => lb _ (g r hr))
      _ = ∑ x,v x*D.mean (fun T => T.depth M.test x) := by
        unfold Lottery.mean;simp_rw [mul_sum];rw [sum_comm]
        apply sum_congr rfl;intro x _;apply sum_congr rfl;intro r _;ring
      _ ≤ ∑ x,v x*b := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (bd x) (hv.1 x))
      _ = b := by rw [←sum_mul,hv.2,one_mul]
  have pos : 0 ≤ L := by
    let x := Classical.choice ‹Nonempty X›
    apply le_trans _ (ub x);exact sum_nonneg (fun r _ => mul_nonneg (A.nonneg r) (Nat.cast_nonneg _))
  exact ⟨L,A,v,pos,le_antisymm (le_csInf ⟨L,mem⟩ lower) (csInf_le ⟨L,lower⟩ mem),good,ub,hv.1,hv.2,lb⟩

def reweight (M : Model X Q Z) (v : X → ℝ) (pos : ∀ x,0 ≤ v x) : Model X Q Z := {M with mass := v, nonneg := pos}

theorem near_hard (M : Model X Q Z) {v : X → ℝ} (pos : ∀ x,0 ≤ v x) (norm : ∑ x,v x = 1)
    {t L : ℝ} (h : t<L) (hard : ∀ T,globalExact M T → L ≤ ∑ x,v x*T.depth M.test x) :
    ∃ (w : X → ℝ) (pw : ∀ x,0 ≤ w x), ∑ x,w x = 1 ∧
      ∀ T : Tree Q Z, exactOn (reweight M w pw) univ T → t < expected (reweight M w pw) univ T := by
  classical
  have cv : Continuous (fun η : ℝ => (1-η)*L) := by fun_prop
  have ev : ∀ᶠ η in 𝓝[>] (0:ℝ), t < (1-η)*L :=
    (cv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_const_lt (by simpa using h)
  have small : ∀ᶠ η in 𝓝[>] (0:ℝ),η<1 := (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)).filter_mono nhdsWithin_le_nhds
  obtain ⟨η,ok,em,ep⟩ := (ev.and (small.and (show ∀ᶠ η in 𝓝[>] (0:ℝ),0<η from self_mem_nhdsWithin))).exists
  have card : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  let w (x : X) := (1-η)*v x+η/Fintype.card X
  have positive (x : X) : 0<w x := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (pos x)) (div_pos ep card)
  refine ⟨w,fun x => (positive x).le,?_,?_⟩
  · simp [w,sum_add_distrib,←mul_sum,norm,ne_of_gt card,field]
  · intro T g
    have exactT : globalExact M T := fun x => g x (mem_univ x) (positive x)
    apply ok.trans_le
    calc
      (1-η)*L ≤ (1-η)*∑ x,v x*T.depth M.test x := mul_le_mul_of_nonneg_left (hard T exactT) (by linarith)
      _ ≤ expected (reweight M w _) univ T := by
        rw [mul_sum];apply sum_le_sum;intro x _
        change (1-η)*(v x*(T.depth M.test x:ℝ)) ≤ w x*(T.depth M.test x:ℝ)
        dsimp [w];nlinarith [mul_nonneg (div_nonneg ep.le card.le) (Nat.cast_nonneg (T.depth M.test x))]

#print axioms optimal_game
#print axioms near_hard
end QueryDiscount
