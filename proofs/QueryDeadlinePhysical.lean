import QueryDeadlineTensor
namespace QueryDiscount.Deadline
open Finset Cert
open scoped BigOperators
variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z]
def power (f : ℕ→ℝ) : ℕ→ℕ→ℝ
  | 0 => fun _ => 1
  | n+1 => conv (power f n) f
noncomputable def certified (M : Model X Q Z) (n b : ℕ) := 1-C M n b
theorem curve_eq (M : Model X Q Z) (norm : ∑x,M.mass x=1) (n b : ℕ) :
    certified M n b=F M (fun _ : Fin n => (univ:Finset X)) b := by
  simp [certified,F,C,mass,localMass,norm]
theorem add (M : Model X Q Z) (norm : ∑x,M.mass x=1) (n m b : ℕ) :
    certified M (n+m) b≤conv (certified M n) (certified M m) b := by
  let S := fun _ : Fin n => (univ:Finset X)
  let T := fun _ : Fin m => (univ:Finset X)
  let U := fun _ : Fin (n+m) => (univ:Finset X)
  have f : join S T=U∘finSumFinEquiv := by funext i;cases i <;> rfl
  have cmp := reindex M finSumFinEquiv b U
  rw [←f] at cmp
  have a : certified M (n+m) b≤F M (join S T) b := by
    change 1-Cert.value M b U≤_
    rw [F,mass_join];have ms : mass M S=1 := by simp [S,mass,localMass,norm]
    have mt : mass M T=1 := by simp [T,mass,localMass,norm]
    rw [ms,mt,one_mul];exact sub_le_sub_left cmp 1
  have sn : certified M n=F M S := funext (curve_eq M norm n)
  have tm : certified M m=F M T := funext (curve_eq M norm m)
  rw [sn,tm];exact a.trans (tensor _ _ _ _)
theorem iid (M : Model X Q Z) (norm : ∑x,M.mass x=1) (n b : ℕ) :
    certified M n b≤power (certified M 1) n b := by
  induction n generalizing b with
  | zero => simp [certified,power,c_zero]
  | succ n ih =>
    apply (add M norm n 1 b).trans
    apply le_left _ ih
    intro k;rw [show certified M 1=F M (fun _ : Fin 1 => (univ:Finset X)) from funext (curve_eq M norm 1)]
    exact atoms _ _ _
theorem physical [Nonempty Z] (M : Model X Q Z) (norm : ∑x,M.mass x=1) {m t : ℝ} (mp : 0≤m)
    (floor : ∀x,m≤M.mass x) (tp : 0≤t) (n) :
    m*(1-power (certified M 1) n ⌊t*n⌋₊)≤1-bestSuccess M t n := by
  have h := iid M norm n ⌊t*n⌋₊
  have l : 1-power (certified M 1) n ⌊t*n⌋₊ ≤ curve M t n := by
    change 1-C M n _≤power (certified M 1) n _ at h;unfold curve;linarith
  exact (mul_le_mul_of_nonneg_left l mp).trans (sandwich M mp floor norm tp n).1
#print axioms iid
#print axioms physical
end QueryDiscount.Deadline
