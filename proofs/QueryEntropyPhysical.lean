import QueryPairBellmanPhysical
import QueryGridRecursion

namespace QueryDiscount.EntropyPhysical
open Finset Filter Cert
open scoped BigOperators Topology
variable {X Q Z R I : Type} [Fintype Q] [Fintype Z] [Fintype R]

/-- A finite one-row entropy strategy. h is the log density on positive
response branches; a zero-response branch needs only the domination inequality. -/
structure Certificate (M : Model X Q Z) (R : Type) where
  cell : R→Finset X
  child : R→Q→Bool→R
  W : R→ℝ
  K : R→ℝ
  q : R→Q→Bool→ℝ
  h : R→Q→Bool→ℝ
  box : ∀r a y,cell (child r a y)=GridRecursion.child M (cell r) a y
  entropy_nonneg : ∀r,0≤K r
  settled : ∀r,known M (cell r) → W r=0
  response_nonneg : ∀r a y,0≤q r a y
  norm : ∀r,0<localMass M (cell r) → ∀a,∑y,q r a y=1
  domination : ∀r,0<localMass M (cell r) → ∀a y,
    localMass M (cell r) * (q r a y * Real.exp (-(h r a y))) ≤ localMass M (cell (child r a y))
  work : ∀r,0<localMass M (cell r) → ∀a,(∑y,q r a y*(-(W (child r a y)-W r+1)))≤0
  entropy : ∀r,0<localMass M (cell r) → ∀a,(∑y,q r a y*(h r a y+K (child r a y)-K r))≤0

theorem prices (M : Model X Q Z) (C : Certificate M R) (δ : ℝ) (dp : 0<δ) :
    ∃a>0,∃l>0,∀r,0<localMass M (C.cell r) →∀i,
      (∑y,C.q r i y*Real.exp (-a*(C.W (C.child r i y)-C.W r+1+δ)))≤1 ∧
      (∑y,C.q r i y*Real.exp (l*(C.h r i y+C.K (C.child r i y)-C.K r-δ)))≤1 := by
  classical
  let pick (f : R→Q→Bool→ℝ) (bound : ∀r,0<localMass M (C.cell r) → ∀i, (∑y,C.q r i y*f r i y)≤0) :
      ∃u>0,∀r,0<localMass M (C.cell r) → ∀i,(∑y,C.q r i y*Real.exp (u*(f r i y-δ)))<1 := by
    have H : ∀ᶠ u in 𝓝[>] (0:ℝ),∀r∈univ.filter (fun r => 0<localMass M (C.cell r)),∀i∈(univ:Finset Q),
        (∑y,C.q r i y*Real.exp (u*(f r i y-δ)))<1 := by
      apply (eventually_all_finset _).mpr;intro r hr
      apply (eventually_all_finset _).mpr;intro i _
      have live := (mem_filter.mp hr).2
      exact moment_small univ (C.q r i) _ (C.norm r live i) ((bound r live i).trans_lt dp)
    obtain ⟨u,hu,up⟩ := (H.and (show ∀ᶠ u in 𝓝[>] (0:ℝ),0<u from self_mem_nhdsWithin)).exists
    exact ⟨u,up,fun r h i => hu r (by simp [h]) i (mem_univ _)⟩
  obtain ⟨a,ap,ha⟩ := pick _ C.work
  obtain ⟨l,lp,hl⟩ := pick _ C.entropy
  refine ⟨a,ap,l,lp,fun r h i => ⟨?_,(hl r h i).le⟩⟩
  convert (ha r h i).le using 1
  apply sum_congr rfl;intro y _;congr 2;ring

variable [Fintype I] [DecidableEq I]
private theorem update_map (f : R→ℝ) (g : I→R) (i : I) (r : R) :
    (fun k => f (Function.update g i r k))=Function.update (fun k => f (g k)) i (f r) := by
  funext k;by_cases e : k=i
  · subst k;simp
  · simp [Function.update_of_ne e]

theorem total_change (f : R→ℝ) (g : I→R) (i : I) (r : R) :
    (∑k,f (Function.update g i r k))=(∑k,f (g k))+(f r-f (g i)) := by
  classical
  have eq := funext_iff.mp (update_map f g i r)
  simp_rw [eq]
  rw [sum_update_of_mem (mem_univ i),sdiff_singleton_eq_erase,←sum_erase_add univ _ (mem_univ i)];ring

/-- Finite physical certification lower from a single row response table, even
when some tilted answers have zero probability under a positive nominal branch. -/
theorem at_prices (M : Model X Q Z) (C : Certificate M R) (δ : ℝ) (dp : 0<δ)
    (a : ℝ) (ap : 0<a) (l : ℝ) (lp : 0<l)
    (price : ∀r,0<localMass M (C.cell r) →∀i,
      (∑y,C.q r i y*Real.exp (-a*(C.W (C.child r i y)-C.W r+1+δ)))≤1 ∧
      (∑y,C.q r i y*Real.exp (l*(C.h r i y+C.K (C.child r i y)-C.K r-δ)))≤1) :
    ∀b (g : I→R) L,
      mass M (C.cell ∘ g)*PairCertificate.lower a l δ (∑i,C.W (g i)) (∑i,C.K (g i)) L b ≤ Cert.value M b (C.cell ∘ g) := by
  classical
  have stopLe (b) (g : I→R) (L) :
      mass M (C.cell ∘ g)*PairCertificate.lower a l δ (∑i,C.W (g i)) (∑i,C.K (g i)) L b≤stop M (C.cell ∘ g) := by
    by_cases done : good M (C.cell ∘ g)
    · rw [stop,if_pos done,show (∑i,C.W (g i))=0 from sum_eq_zero (fun i _ => C.settled _ (done i))]
      exact mul_nonpos_of_nonneg_of_nonpos (mass_pos _ _) (PairCertificate.settled_lower _ _ _ _ _ _ ap.le dp.le)
    · rw [stop,if_neg done]
      exact mul_le_of_le_one_right (mass_pos _ _) (PairCertificate.stopped _ _ _ _ _ _ _ lp.le dp.le (sum_nonneg (fun i _ => C.entropy_nonneg _)))
  intro b
  induction b with
  | zero => exact fun g L => stopLe 0 g L
  | succ b ih =>
    intro g L
    apply floor_value _ _ _ (stopLe (b+1) g L)
    rintro ⟨i,u⟩
    let dest (y : Bool) := Function.update g i (C.child (g i) u y)
    let p (y : Bool) := C.q (g i) u y * Real.exp (-(C.h (g i) u y))
    have bx (y : Bool) : C.cell ∘ dest y=next M (C.cell ∘ g) (i,u) y := by
      funext k;by_cases e : k=i
      · subst k;simp [dest,next,C.box,GridRecursion.child,Function.comp_def]
      · simp [dest,next,Function.update_of_ne e]
    by_cases hg : 0<localMass M (C.cell (g i))
    · have change (y : Bool) : p y*Real.exp (C.h (g i) u y)=C.q (g i) u y := by
        dsimp [p];rw [Real.exp_neg];field_simp
      have move := PairCertificate.one_step p (C.q (g i) u) (C.h (g i) u) (fun y => ∑k,C.W (dest y k)) (fun y => ∑k,C.K (dest y k))
        a l δ (∑k,C.W (g k)) (∑k,C.K (g k)) L b (C.norm (g i) hg u) change
      have small := price (g i) hg u
      simp only [dest,total_change] at move
      have work := small.1
      have ent := small.2
      have wk : (∑y,C.q (g i) u y*Real.exp (-a*((∑k,C.W (g k))+(C.W (C.child (g i) u y)-C.W (g i))-(∑k,C.W (g k))+1+δ)))≤1 := by
        simpa [add_sub_cancel_left] using work
      have ek : (∑y,C.q (g i) u y*Real.exp (l*(C.h (g i) u y+((∑k,C.K (g k))+(C.K (C.child (g i) u y)-C.K (g i)))-(∑k,C.K (g k))-δ)))≤1 := by
        convert ent using 1;apply sum_congr rfl;intro y _;congr 2;ring
      have result := move wk ek
      have one (y : Bool) : mass M (C.cell ∘ g)*p y *
          PairCertificate.lower a l δ ((∑k,C.W (g k))+(C.W (C.child (g i) u y)-C.W (g i))) ((∑k,C.K (g k))+(C.K (C.child (g i) u y)-C.K (g i))) (L-C.h (g i) u y) b ≤ Cert.value M b (C.cell ∘ dest y) := by
        have md : mass M (C.cell ∘ g)*p y ≤ mass M (C.cell ∘ dest y) := by
          let f (r : R) := localMass M (C.cell r)
          change (∏k,f (g k))*p y ≤ ∏k,f (Function.update g i (C.child (g i) u y) k)
          have upd := update_map f g i (C.child (g i) u y)
          rw [upd,prod_update_of_mem (mem_univ i),sdiff_singleton_eq_erase,←prod_erase_mul univ (fun k => f (g k)) (mem_univ i),mul_assoc]
          have cmp := mul_le_mul_of_nonneg_left (C.domination _ hg u y)
            (show 0≤∏k∈univ.erase i,f (g k) from prod_nonneg (fun k _ => sum_nonneg (fun x _ => M.nonneg x)))
          simpa only [mul_comm (f (C.child (g i) u y))] using cmp
        have h := ih (dest y) (L-C.h (g i) u y)
        simp only [dest,total_change] at h
        by_cases non : 0≤PairCertificate.lower a l δ ((∑k,C.W (g k))+(C.W (C.child (g i) u y)-C.W (g i))) ((∑k,C.K (g k))+(C.K (C.child (g i) u y)-C.K (g i))) (L-C.h (g i) u y) b
        · exact (mul_le_mul_of_nonneg_right md non).trans h
        · exact (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mass_pos _ _) (mul_nonneg (C.response_nonneg ..) (Real.exp_nonneg _))) (le_of_not_ge non)).trans (bounds ..).1
      have main := mul_le_mul_of_nonneg_left result (mass_pos M (C.cell ∘ g))
      rw [mul_sum] at main
      simp_rw [←mul_assoc] at main
      have z := main.trans (sum_le_sum (s:=univ) (fun y _ => one y))
      simpa only [Fintype.sum_bool,bx] using z
    · have mass0 : mass M (C.cell ∘ g)=0 := by
        apply prod_eq_zero (mem_univ i)
        exact le_antisymm (le_of_not_gt hg) (sum_nonneg (fun x _ => M.nonneg x))
      rw [mass0,zero_mul]
      exact add_nonneg (bounds ..).1 (bounds ..).1

theorem finite (M : Model X Q Z) (C : Certificate M R) (δ : ℝ) (dp : 0<δ) :
    ∃a>0,∃l>0,∀b (g : I→R) L,
      mass M (C.cell ∘ g)*PairCertificate.lower a l δ (∑i,C.W (g i)) (∑i,C.K (g i)) L b ≤ Cert.value M b (C.cell ∘ g) := by
  obtain ⟨a,ap,l,lp,price⟩ := prices M C δ dp
  exact ⟨a,ap,l,lp,at_prices M C δ dp a ap l lp price⟩

#print axioms finite
end QueryDiscount.EntropyPhysical
