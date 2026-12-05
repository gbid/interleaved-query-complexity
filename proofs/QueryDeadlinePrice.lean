import QueryHistogram
namespace QueryDiscount.Deadline.Price
open Finset Set
open scoped BigOperators
variable {X : Type} [Fintype X] [Nonempty X]

noncomputable def level (s t : ℝ) (k : ℕ) := Real.exp (s*((k:ℝ)-t))
noncomputable def value (d : ℕ) (Q : ℕ→(X→ℝ)→ℝ) (t s : ℝ) (p : X→ℝ) :=
  level s t 0 + ∑k∈range d,(level s t (k+1)-level s t k)*Q (k+1) p

theorem telescope (d : ℕ) (f q : ℕ→ℝ) :
    (∑k∈range d,(q k-q (k+1))*f k)+q d*f d =
      q 0*f 0+∑k∈range d,(f (k+1)-f k)*q (k+1) := by
  induction d with
  | zero => simp
  | succ k ih => rw [sum_range_succ,sum_range_succ];linear_combination ih

theorem price_saddle (d : ℕ) (Q : ℕ→(X→ℝ)→ℝ) (t K : ℝ) (Kp : 0≤K)
    (start : ∀p∈stdSimplex ℝ X,Q 0 p=1)
    (pos : ∀p∈stdSimplex ℝ X,0≤Q d p)
    (decr : ∀p∈stdSimplex ℝ X,∀k<d,Q (k+1) p≤Q k p)
    (cont : ∀k,ContinuousOn (Q k) (stdSimplex ℝ X))
    (conc : ∀k,ConcaveOn ℝ (stdSimplex ℝ X) (Q k)) :
    ∃s∈Icc 0 K,∃p∈stdSimplex ℝ X,∀u∈Icc 0 K,∀q∈stdSimplex ℝ X,
      value d Q t s q ≤ value d Q t u p := by
  classical
  have asAtom (p : X→ℝ) (hp : p∈stdSimplex ℝ X) (s) :
      value d Q t s p =
        (∑k∈range d,(Q k p-Q (k+1) p)*level s t k)+Q d p*level s t d := by
    rw [telescope,start p hp,one_mul];rfl
  have priceConv (p : X→ℝ) (hp : p∈stdSimplex ℝ X) :
      ConvexOn ℝ (Icc 0 K) (fun s => value d Q t s p) := by
    have entry (k : ℕ) (c : ℝ) (hc : 0≤c) :
        ConvexOn ℝ (Icc 0 K) (fun s => c*level s t k) := by
      refine ⟨convex_Icc ..,?_⟩
      intro x _ y _ a b ha hb hab
      have ex := convexOn_exp.2 (x:=x*((k:ℝ)-t)) (y:=y*((k:ℝ)-t)) trivial trivial ha hb hab
      simp only [smul_eq_mul] at ex ⊢
      unfold level
      calc
        _ = c*Real.exp (a*(x*(k-t))+b*(y*(k-t))) := by ring_nf
        _ ≤ _ := (mul_le_mul_of_nonneg_left ex hc).trans_eq (by ring)
    refine ⟨convex_Icc ..,?_⟩
    intro x hx y hy a b ha hb hab
    simp only [asAtom p hp,smul_eq_mul,mul_add,mul_sum]
    have tail := (entry d (Q d p) (pos p hp)).2 hx hy ha hb hab
    have each (k) (hk : k∈range d) := (entry k (Q k p-Q (k+1) p)
      (sub_nonneg.mpr (decr p hp k (mem_range.mp hk)))).2 hx hy ha hb hab
    simp only [smul_eq_mul] at tail each
    have S := sum_le_sum each
    rw [sum_add_distrib] at S
    linarith
  have priorConc (s : ℝ) (hs : s∈Icc 0 K) : ConcaveOn ℝ (stdSimplex ℝ X) (value d Q t s) := by
    refine ⟨convex_stdSimplex ..,?_⟩
    intro p hp q hq a b ha hb hab
    have each (k) (_ : k∈range d) :
        a*((level s t (k+1)-level s t k)*Q (k+1) p)+
        b*((level s t (k+1)-level s t k)*Q (k+1) q) ≤
        (level s t (k+1)-level s t k)*Q (k+1) (a • p + b • q) := by
      have w : 0≤level s t (k+1)-level s t k := by
        apply sub_nonneg.mpr;apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ hs.1
        push_cast;linarith
      have H := (conc (k+1)).2 hp hq ha hb hab
      simp only [smul_eq_mul] at H
      calc
        _ = (level s t (k+1)-level s t k)*(a*Q (k+1) p+b*Q (k+1) q) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left H w
    have S := sum_le_sum each
    rw [sum_add_distrib] at S
    simp only [value,smul_eq_mul,mul_add,mul_sum]
    linear_combination S + level s t 0 * hab
  have sc (p : X→ℝ) : Continuous (fun s => value d Q t s p) := by unfold value level;fun_prop
  have pc (s : ℝ) : ContinuousOn (value d Q t s) (stdSimplex ℝ X) := by
    unfold value;apply ContinuousOn.add continuousOn_const
    apply continuousOn_finsetSum;intro k _;exact continuousOn_const.mul (cont _)
  exact Sion.exists_isSaddlePointOn (nonempty_Icc.mpr Kp) (convex_Icc 0 K) isCompact_Icc
    (fun p _ => (sc p).continuousOn.lowerSemicontinuousOn) (fun p hp => (priceConv p hp).quasiconvexOn)
    (convex_stdSimplex ℝ X) ⟨_,single_mem_stdSimplex ℝ (Classical.choice ‹Nonempty X›)⟩
    (isCompact_stdSimplex ℝ X) (fun s _ => (pc s).upperSemicontinuousOn)
    (fun s hs => (priorConc s hs).quasiconcaveOn)
#print axioms price_saddle
end QueryDiscount.Deadline.Price
