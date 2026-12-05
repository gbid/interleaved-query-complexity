import QueryCertPhysical
namespace QueryDiscount.Deadline
open Finset
open scoped BigOperators
def jump (f : ℕ→ℝ) : ℕ→ℝ
  | 0 => f 0
  | n+1 => f (n+1)-f n
theorem jump_sum (f : ℕ→ℝ) (n) : ∑i∈range (n+1),jump f i=f n := by
  induction n with
  | zero => simp [jump]
  | succ n ih => rw [sum_range_succ,ih,jump];ring
theorem jump_pos {f : ℕ→ℝ} (pos : 0≤f 0) (mono : Monotone f) (n) : 0≤jump f n := by
  cases n with
  | zero => exact pos
  | succ n => exact sub_nonneg.mpr (mono (Nat.le_succ n))
def conv (f g : ℕ→ℝ) (n : ℕ) :=
  ∑j∈range (n+1),∑i∈range (n+1),if i+j≤n then jump f i*jump g j else 0
theorem comm (f g : ℕ→ℝ) (n : ℕ) : conv f g n=conv g f n := by
  unfold conv;rw [sum_comm];apply sum_congr rfl;intro i _
  apply sum_congr rfl;intro j _;rw [Nat.add_comm,mul_comm]
theorem sum_jumps (f g : ℕ→ℝ) (n : ℕ) : conv f g n=∑j∈range (n+1),f (n-j)*jump g j := by
  unfold conv;apply sum_congr rfl;intro j hj
  have js := mem_range.mp hj
  calc
    _ = ∑i∈range (n-j+1),(if i+j≤n then jump f i*jump g j else 0) := by
      symm;apply sum_subset (range_mono (by omega))
      intro i _ h;rw [if_neg];simp only [mem_range] at h;omega
    _ = ∑i∈range (n-j+1),jump f i*jump g j := by
      apply sum_congr rfl;intro i hi;rw [if_pos];have := mem_range.mp hi;omega
    _ = _ := by rw [←sum_mul,jump_sum]
theorem le_left {f g h : ℕ→ℝ} (mono : ∀j,0≤jump h j) (rel : ∀j,f j≤g j) (n) :
    conv f h n≤conv g h n := by
  simp only [sum_jumps];exact sum_le_sum (fun j _ => mul_le_mul_of_nonneg_right (rel _) (mono j))
theorem split_le {f a b g : ℕ→ℝ} (mono : ∀j,0≤jump g j) (f0 : 0≤f 0)
    (step : ∀k,a k+b k≤f (k+1)) (n) :
    conv a g n+conv b g n≤conv f g (n+1) := by
  simp only [sum_jumps,←sum_add_distrib]
  rw [sum_range_succ (f:=fun j => f (n+1-j)*jump g j) (n+1)]
  have last : 0≤f (n+1-(n+1))*jump g (n+1) := by simpa using mul_nonneg f0 (mono (n+1))
  apply (le_add_of_nonneg_right last).trans' (sum_le_sum ?_)
  intro j hj;have z := mem_range.mp hj
  rw [←add_mul,show n+1-j=(n-j)+1 by omega]
  exact mul_le_mul_of_nonneg_right (step _) (mono j)
theorem at_zero (f g : ℕ→ℝ) : conv f g 0=f 0*g 0 := by simp [conv,jump]
end QueryDiscount.Deadline
