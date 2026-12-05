import QueryRowLaw
import QueryUniversalCoins
namespace QueryDiscount.Histogram
open Finset
open scoped BigOperators
variable {X Q Z R : Type} [Fintype X] [Fintype R]
def validity (M : Model X Q Z) (A : R→Tree Q Z) (x : X) (j : R) :=
  M.valid x ((A j).output M.test x)
def visits (M : Model X Q Z) (A : R→Tree Q Z) (x : X) (j : R) :=
  (A j).depth M.test x
noncomputable def coeff (M : Model X Q Z) (A : R→Tree Q Z) (x : X) (j : R) : ℝ :=
  if validity M A x j then 1 else 0
noncomputable def rates (M : Model X Q Z) (A : R→Tree Q Z) (t : ℝ) (x : X) (j : R) :=
  t-(visits M A x j:ℝ)

open Classical in
theorem histogram_replay (M : Model X Q Z) (A : R → Tree Q Z) (w : R → ℝ)
    (wp : ∀j,0<w j) (wn : ∑ j,w j=1) (guess : (x : X)→ ok (validity M A x))
    (dg : ∀x,visits M A x (guess x).val=0) (z : Z)
    (n : ℕ) (x : Fin n→X) (s t : ℝ) (sp : 0≤s)
    (slope : 0≤logSlope (fun i => coeff M A (x i)) (fun i => rates M A t (x i)) w s)
    (pin : s=0 ∨ logSlope (fun i => coeff M A (x i)) (fun i => rates M A t (x i)) w s=0) :
    let k (v : X) := Fintype.card {i // x i=v}
    let V (v : X) := den w (validity M A v) (visits M A v) s
    let P (v : X) := law w (validity M A v) (visits M A v) s
    Real.exp (logScore (fun i => coeff M A (x i)) (fun i => rates M A t (x i)) w s) ≤
      (∏ v,(k v+1:ℝ)^(Fintype.card (ok (validity M A v)))*
        ((1+((Fintype.card (ok (validity M A v)):ℝ)+1)/P v (guess v))^(Fintype.card (ok (validity M A v)))*
          Real.exp (s*∑ j : ok (validity M A v),(visits M A v j.val:ℝ)))) *
        (cappedLottery A w (fun r => (wp r).le) wn z n ⌊t*n⌋₊).mean (successAt (copies M (Fin n)) x) := by
  classical
  intro k V P
  let c := validity M A
  let d := visits M A
  let m v := meanDepth w (c v) (d v) s
  let e : (Σ v : X,Fin (k v)) ≃ Fin n :=
    (Equiv.sigmaCongrRight (fun v => (Fintype.equivFin {i // x i=v}).symm)).trans (Equiv.sigmaFiberEquiv x)
  have tags (v : X) (i : Fin (k v)) : x (e ⟨v,i⟩)=v :=
    ((Fintype.equivFin {i // x i=v}).symm i).property
  have regroup (f : X→ℝ) : ∑ i,f (x i)=∑ v,f v*k v := by
    rw [←e.sum_comp (fun i => f (x i)), Fintype.sum_sigma];simp [tags,mul_comm]
  have count : (∑ v,(k v:ℝ))=n := by simpa using (regroup (fun _ => 1)).symm
  have row v := row_certificate w wp wn (c v) (d v) (guess v) (dg v) s t sp
  have sl : logSlope (fun i => coeff M A (x i)) (fun i => rates M A t (x i)) w s =
      t*n-∑ v,m v*k v := by
    calc
      _ = ∑ i,(t-m (x i)) := sum_congr rfl (fun i _ => (row (x i)).2.2.2.2.2.2.2)
      _ = _ := by rw [sum_sub_distrib,regroup m];simp [mul_comm]
  have fits : (∑ v,m v*k v)≤t*n := by rw [sl] at slope;linarith
  have active : s=0 ∨ (∑ v,m v*k v)=t*n := by rw [sl] at pin;rcases pin with h|h;exact Or.inl h;exact Or.inr (by linarith)
  have result := QueryTypes.grouped_tilted_lower P (fun _ j => w j.val)
    (fun v => (row v).2.2.1) (fun v => (row v).2.2.2.1) (fun v j => d v j.val) guess
    (fun v j => by rw [show d v (guess v).val=0 from dg v];omega) k m V s (t*n) sp
    (fun v => (row v).1.le) (fun v => (row v).2.2.2.2.2.1) (fun _ => rfl) fits active
  have physical := realize_grouped M A w (fun r => (wp r).le) wn z n (t*n) k id x e tags
    (fun v (j : ok (c v)) => j.val) (fun _ => Subtype.val_injective) (fun v j => j.property)
  have form : Real.exp (logScore (fun i => coeff M A (x i)) (fun i => rates M A t (x i)) w s) =
      (∏ v,V v^(k v))*Real.exp (s*(t*n)) := by
    unfold logScore;rw [Real.exp_sum]
    have eq (i : Fin n) : atom (fun i => coeff M A (x i)) (fun i => rates M A t (x i)) w s i =
        Real.exp (s*t)*V (x i) := (row (x i)).2.2.2.2.2.2.1
    have all : (∏ i : Fin n,Real.exp (Real.log (atom (fun i => coeff M A (x i)) (fun i => rates M A t (x i)) w s i))) =
        ∏ i : Fin n,Real.exp (s*t)*V (x i) := by
      apply prod_congr rfl;intro i _;rw [eq];exact Real.exp_log (mul_pos (Real.exp_pos _) (row _).1)
    rw [all]
    rw [prod_mul_distrib,←e.prod_comp (fun i => V (x i)),Fintype.prod_sigma]
    simp only [tags,prod_const,card_univ,Fintype.card_fin]
    rw [←Real.exp_nat_mul,mul_comm];congr 2;ring
  rw [form]
  apply result.trans;apply mul_le_mul_of_nonneg_left physical
  apply prod_nonneg;intro v _
  positivity [(row v).2.2.1 (guess v)]
#print axioms histogram_replay
end QueryDiscount.Histogram
