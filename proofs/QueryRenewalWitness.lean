import QueryMarginalLimit
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
namespace QueryDiscount.MarginalKernel
open Finset
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type}

/-- Unnormalized stationary integral over block/position pairs; the integer
r is one less than the strictly positive block length. -/
def occupancy (q : A→ℝ≥0∞) (r : A→ℕ) (f : A→ℕ→ℝ≥0∞) :=
  ∑'a,q a*(∑j∈range (r a+1),f a j)
def renew (q : A→ℝ≥0∞) (r : A→ℕ) (f : A→ℕ→ℝ≥0∞) (a : A) (j : ℕ) :=
  if j<r a then f a (j+1) else ∑'b,q b*f b 0

/-- Incoming and outgoing flow agree on every nonnegative observable,
including on countably many possible finite words of unequal lengths. -/
theorem invariant (q : A→ℝ≥0∞) (norm : ∑'a,q a=1) (r : A→ℕ) (f : A→ℕ→ℝ≥0∞) :
    occupancy q r (renew q r f)=occupancy q r f := by
  let initial:=∑'b,q b*f b 0
  let interior (a) := ∑j∈range (r a),f a (j+1)
  have tail (a) : (∑j∈range (r a+1),renew q r f a j)=interior a+initial := by
    rw [sum_range_succ];simp only [renew,lt_irrefl,ite_false]
    congr 1;apply sum_congr rfl;intro i hi;rw [if_pos (mem_range.mp hi)]
  have original (a) : (∑j∈range (r a+1),f a j)=interior a+f a 0 := sum_range_succ' _ _
  unfold occupancy
  simp_rw [tail,original,mul_add,ENNReal.tsum_add,ENNReal.tsum_mul_right,norm,one_mul]
  rfl

theorem stationary_mass (q : A→ℝ≥0∞) (r : A→ℕ) :
    occupancy q r (fun _ _ => 1)=∑'a,q a*((r a:ℝ≥0∞)+1) := by
  unfold occupancy;simp

/-- Marked-start observables are integrated against the original block law,
before division by the mean block length. -/
theorem marked_start (q : A→ℝ≥0∞) (r : A→ℕ) (f : A→ℝ≥0∞) :
    occupancy q r (fun a j => if j=0 then f a else 0)=∑'a,q a*f a := by
  unfold occupancy;simp
#print axioms invariant
#print axioms marked_start
end
end QueryDiscount.MarginalKernel
