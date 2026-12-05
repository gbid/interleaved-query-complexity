import QueryGenericTilt
import QuerySequentialFailure

namespace QueryDiscount.SerialReplacement
open Finset Filter RiskMoment GenericTilt Adaptive
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z]

def depth (M : Model X Q Z) (T : Tree Q Z) (x : X) : ℝ := T.depth M.test x
def Optimal (M : Model X Q Z) (C : Tree Q Z) (T : Tree Q Z) :=
  Exact M univ T ∧ (∑x,M.mass x*depth M T x)=(∑x,M.mass x*depth M C x)

/-- Every physical one-row tree can be charged against one minimum-mean exact
tree at the same positive price. Tied optimal predictors are kept separately. -/
theorem one (M : Model X Q Z) (positive : ∀x,0<M.mass x) (norm : ∑x,M.mass x=1)
    (C : Tree Q Z) (ec : Exact M univ C)
    (opt : ∀T,Exact M univ T → (∑x,M.mass x*depth M C x)≤(∑x,M.mass x*depth M T x)) :
    ∃ (s : ℝ) (g : Tree Q Z→Tree Q Z),0<s ∧ (∀T,Optimal M C (g T)) ∧
      ∀T,localScore M (depth M (g T)) T s≤1 := by
  classical
  let pick (T : Tree Q Z) : Tree Q Z := if Optimal M C T then T else C
  have good (T) : Optimal M C (pick T) := by
    dsimp [pick];split
    · assumption
    · exact ⟨ec,rfl⟩
  have each (T : Tree Q Z) (_ : T∈catalogue Q Z (Fintype.card X)) :
      ∀ᶠ s in 𝓝[>] (0:ℝ), localScore M (depth M (pick T)) T s≤1 := by
    apply candidate_window M positive norm
    intro exactT
    by_cases best : Optimal M C T
    · exact Or.inl (by simp [pick,best,depth])
    · right
      have strict := lt_of_le_of_ne (opt T exactT) (fun eq => best ⟨exactT,eq.symm⟩)
      simpa only [pick,if_neg best,depth] using strict
  have all := (eventually_all_finset _).mpr each
  obtain ⟨s,hs,sp⟩ := (all.and (show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin)).exists
  choose short cat cmp using (fun T => reduce_tree M T (univ:Finset X))
  refine ⟨s,fun T => pick (short T),sp,fun T => good _,fun T => ?_⟩
  apply le_trans _ (hs (short T) (by simpa using cat T))
  unfold localScore
  apply sum_le_sum;intro x _
  obtain ⟨out,cost⟩ := cmp T x (mem_univ _)
  rw [out]
  split <;> try rfl
  apply mul_le_mul_of_nonneg_left _ (M.nonneg x)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ sp.le
  exact sub_le_sub_left (Nat.cast_le.mpr cost) _

/-- Product of row charges along an arbitrary raw-feedback policy. The weights
are subprobabilities, thereby including the probability of actual wrong guesses. -/
theorem product (M : Model X Q Z) (positive : ∀x,0<M.mass x) (norm : ∑x,M.mass x=1)
    (C : Tree Q Z) (ec : Exact M univ C)
    (opt : ∀T,Exact M univ T → (∑x,M.mass x*depth M C x)≤(∑x,M.mass x*depth M T x)) :
    ∃ (s : ℝ) (g : Tree Q Z→Tree Q Z),0<s ∧ (∀T,Optimal M C (g T)) ∧
      ∀n (P : Plan X (Tree Q Z) n),
      (∑w,if hit (fun T x => !(M.valid x (T.output M.test x))) P w then 0 else
        weight (fun _ => M.mass) P w * Real.exp (s*(payoff (depth M) (P.map g) w-payoff (depth M) P w))) ≤ 1 := by
  classical
  obtain ⟨s,g,sp,good,one⟩ := one M positive norm C ec opt
  let p (T : Tree Q Z) (x : X) := if M.valid x (T.output M.test x) then M.mass x *
    Real.exp (s*(depth M (g T) x-depth M T x)) else 0
  have pp (T x) : 0≤p T x := by dsimp [p];split <;> first | exact mul_nonneg (M.nonneg _) (Real.exp_nonneg _) | exact le_rfl
  have sub (n) (P : Plan X (Tree Q Z) n) : (∑w,weight p P w)≤1 := by
    induction P with
    | stop => change (∑_ : Unit,(1:ℝ))≤1;simp
    | step T k ih =>
      change (∑w:X×_,p T w.1*weight p (k w.1) w.2)≤1
      rw [Fintype.sum_prod_type];simp_rw [←mul_sum]
      exact (sum_le_sum (fun x _ => mul_le_of_le_one_right (pp T x) (ih x))).trans (one T)
  refine ⟨s,g,sp,good,fun n P => ?_⟩
  apply le_trans _ (sub n P)
  apply le_of_eq;apply sum_congr rfl;intro w _
  induction P with
  | stop => simp [payoff,hit,weight,Plan.map]
  | step T k ih =>
    simp only [hit,weight,payoff,Plan.map]
    rw [show s*(depth M (g T) w.1+payoff (depth M) ((k w.1).map g) w.2-
      (depth M T w.1+payoff (depth M) (k w.1) w.2)) =
        s*(depth M (g T) w.1-depth M T w.1)+s*(payoff (depth M) ((k w.1).map g) w.2-payoff (depth M) (k w.1) w.2) by ring,Real.exp_add]
    have eq := ih w.1 w.2 (mem_univ _)
    cases t : M.valid w.1 (T.output M.test w.1) <;>
      cases hitv : hit (fun T x => !M.valid x (T.output M.test x)) (k w.1) w.2 <;>
      simp [p,t,hitv] at eq ⊢ <;> rw [←eq] <;> first | ac_rfl | simp

#print axioms one
#print axioms product
end QueryDiscount.SerialReplacement
