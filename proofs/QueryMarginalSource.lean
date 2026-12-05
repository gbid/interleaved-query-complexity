import QueryMarginalPrice
import QueryReliabilityGame
namespace QueryDiscount.MarginalKernel
open Finset
open scoped BigOperators
noncomputable section
variable {X Q Z : Type} [Fintype X] [DecidableEq X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

/-- One known product-marginal source is simultaneously hard at every
specified integer cap. All programs can know the source before choosing their
probes. The number of caps and the moment correction are finite factors. -/
theorem operational (M : Model X Q Z) (p : Cert.Law X) (pp : ∀x,0<p.p x)
    {C : ℝ} (one : 1≤C) (cp : ∀x,1≤C*p.p x) (n k H : ℕ) :
    ∃P : Cert.Law (Fin n→X),
      (∀S : Finset (Fin n),S.card≤k → ∀w,(∑x,P.p x*cylinder S w x)=marginal p.p S w) ∧
      ∀b≤H,∀T : Tree (Fin n×Q) (Fin n→Z),(∀x,T.depth (copies M (Fin n)).test x≤b) →
      Cert.err (copies M (Fin n)) b ≤ ((H:ℝ)+1)*budget (Fin n) k C*
        ∑x,P.p x*(1-successAt (copies M (Fin n)) x T) := by
  classical
  let L:=copies M (Fin n)
  choose q pos norm hard using fun b : Fin (H+1) => Cert.finite_hard L b.val
  let v (x : Fin n→X) := (∑b,q b x)/((H:ℝ)+1)
  have dn : (0:ℝ)<H+1 := by positivity
  have vn (x) : 0≤v x := div_nonneg (sum_nonneg fun b _ => pos b x) dn.le
  have vt : ∑x,v x=1 := by
    unfold v;rw [←sum_div,sum_comm];simp [norm,dn.ne']
  let r := repair v p.p k C
  have R := repair_law p.p p.norm pp v vt vn k one cp
  let P : Cert.Law (Fin n→X) := ⟨r,R.2.1,R.2.2.2⟩
  refine ⟨P,R.2.2.1,?_⟩
  intro b bh T cap
  let j : Fin (H+1) := ⟨b,by omega⟩
  have bv : 0<budget (Fin n) k C := budget_pos (zero_le_one.trans one) _
  have compare (x) : q j x≤((H:ℝ)+1)*budget (Fin n) k C*P.p x := by
    have single := single_le_sum (s:=univ) (fun b _ => pos b x) (mem_univ j)
    have rep := (div_le_iff₀ bv).mp (R.1 x)
    change v x ≤ r x*budget (Fin n) k C at rep
    have scaled := (div_le_iff₀ dn).mp rep
    change _≤((H:ℝ)+1)*budget (Fin n) k C*r x
    exact single.trans (scaled.trans_eq (by ring))
  apply (hard j T cap).trans
  rw [mul_sum];apply sum_le_sum;intro x _
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right (compare x)
  unfold successAt;split <;> norm_num
#print axioms operational
end
end QueryDiscount.MarginalKernel
