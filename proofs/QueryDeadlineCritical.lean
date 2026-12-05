import QueryDeadlineSaddle
namespace QueryDiscount.Deadline
open Finset Cert
open scoped BigOperators
variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z]
theorem last_probe (M : Model X Q Z) (norm : ∑x,M.mass x=1) (d n b : ℕ) (cap : b<n*(d+1)) :
    (C M 1 d)^n≤C M n b := by
  have nb : n≠0 := by intro h;simp [h] at cap
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero nb
  have row : ∀j : ℕ,(C M 1 d)^(j+1)≤C M (j+1) (j*(d+1)+d) := by
    intro j;induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ]
      have h := (mul_le_mul_of_nonneg_right ih (c_bounds M norm 1 d).1).trans
        (cross M (j+1) 1 (j*(d+1)+d) d)
      convert h using 2 <;> ring
  exact (row k).trans (antitone M _ (show b≤k*(d+1)+d by rw [Nat.succ_mul] at cap;omega))
theorem physical_last [Nonempty X] [Nonempty Z] (M : Model X Q Z) (p q : Law X) {a m : ℝ} (ap : 0≤a)
    (dom : ∀x,a*p.p x≤q.p x) (mp : 0≤m) (floor : ∀x,m≤q.p x) {t : ℝ} (tp : 0≤t)
    (d n : ℕ) (cap : ⌊t*n⌋₊<n*(d+1)) :
    m*(a*C (LModel M p) 1 d)^n ≤ iidErr M q t n := by
  rw [mul_pow]
  have h := mul_le_mul_of_nonneg_left (last_probe (LModel M p) p.norm d n _ cap) (pow_nonneg ap n)
  have compare : a^n*C (LModel M p) n ⌊t*n⌋₊≤C (LModel M q) n ⌊t*n⌋₊ := by
    simpa [C] using cert_dom M p q ap dom (fun _ : Fin n => (univ:Finset X)) ⌊t*n⌋₊
  exact (mul_le_mul_of_nonneg_left (h.trans compare) mp).trans (sandwich (LModel M q) mp floor q.norm tp n).1
#print axioms physical_last
end QueryDiscount.Deadline
