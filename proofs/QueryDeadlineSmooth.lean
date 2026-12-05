import QueryDeadlinePhysical
import QueryPriorNet
namespace QueryDiscount.Deadline
open Finset Cert
open scoped BigOperators
variable {X Q Z I : Type} [Fintype X] [Fintype Q] [Fintype Z] [Fintype I] [DecidableEq I]
theorem cert_dom (M : Model X Q Z) (p q : Law X) {a : ℝ} (ap : 0≤a) (dom : ∀x,a*p.p x≤q.p x)
    (S : Box X I) (b : ℕ) :
    a^(Fintype.card I)*Cert.value (LModel M p) b S≤Cert.value (LModel M q) b S := by
  let P := LModel M p
  let U := LModel M q
  have cmp (S : Box X I) : a^(Fintype.card I)*mass P S≤mass U S := by
    unfold mass;rw [show a^Fintype.card I=∏_i : I,a by simp,←prod_mul_distrib]
    apply prod_le_prod₀ (fun i _ => mul_nonneg ap (sum_nonneg (fun _ _ => p.nn _)))
    intro i _;unfold localMass;rw [mul_sum];exact sum_le_sum (fun x _ => dom x)
  have leaf (S : Box X I) : a^(Fintype.card I)*stop P S≤stop U S := by
    by_cases g : good P S
    · simp [stop,g,show good U S from g]
    · simp [stop,g,show ¬good U S from g,cmp S]
  have nn := pow_nonneg ap (Fintype.card I)
  induction b generalizing S with
  | zero => exact leaf S
  | succ k ih =>
    apply floor_value _ _ _
    · exact (mul_le_mul_of_nonneg_left (base P _ S) nn).trans (leaf S)
    · intro j
      have h := mul_le_mul_of_nonneg_left (split P k S j) nn
      rw [mul_add] at h;exact h.trans (add_le_add (ih (next P S j true)) (ih (next P S j false)))
theorem robust_lower [Nonempty X] [Nonempty Z] (M : Model X Q Z) (p q : Law X) {a m t : ℝ} (ap : 0≤a)
    (dom : ∀x,a*p.p x≤q.p x) (mp : 0≤m) (floor : ∀x,m≤q.p x) (tp : 0≤t) (n) :
    m*(a^n*(1-power (certified (LModel M p) 1) n ⌊t*n⌋₊)) ≤ iidErr M q t n := by
  let b := ⌊t*n⌋₊
  have d := iid (LModel M p) p.norm n b
  have low : 1-power (certified (LModel M p) 1) n b≤C (LModel M p) n b := by
    change 1-C (LModel M p) n b≤_ at d;linarith
  have compare : a^n*C (LModel M p) n b≤C (LModel M q) n b := by
    simpa [C] using cert_dom M p q ap dom (fun _ : Fin n => (univ:Finset X)) b
  exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left low (pow_nonneg ap n)).trans compare) mp).trans
    (sandwich (LModel M q) mp floor q.norm tp n).1
#print axioms robust_lower
end QueryDiscount.Deadline
