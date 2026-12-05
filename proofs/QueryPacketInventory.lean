import QueryVarianceClock

namespace QueryDiscount.PacketInventory
open Finset
open scoped BigOperators
variable {S E : Type} [Fintype S] [Fintype E]

/-- The state with action masses k and deterministic transition columns b. -/
def inventory (start : S→ℝ) (b : E→S→ℝ) (k : E→ℝ) (s : S) :=
  start s+∑e,k e*b e s

omit [Fintype S] in
/-- Charging the rest of the open packet on every tape costs at most one
packet per edge in each inventory coordinate. -/
theorem mismatch (start : S→ℝ) (b : E→S→ℝ) (k j : E→ℝ) (s : S) (δ : ℝ)
    (col : ∀e,|b e s|≤1) (diff : ∀e,|k e-j e|≤δ) :
    |inventory start b k s-inventory start b j s|≤Fintype.card E*δ := by
  have eq : inventory start b k s-inventory start b j s=∑e,(k e-j e)*b e s := by
    simp [inventory,sub_mul,sum_sub_distrib]
  rw [eq]
  calc
    _ ≤ ∑e,|(k e-j e)*b e s| := Finset.abs_sum_le_sum_abs .. 
    _ ≤ ∑_ : E,δ := by
      apply sum_le_sum
      intro i _
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (col i) (abs_nonneg _)).trans (by simpa using diff i)
    _ = _ := by simp

/-- The minimum completion-variance potential charges the deterministic
conditional variance of every completed path, allowing negative inventories. -/
theorem mandatory (start : S→ℝ) (b : E→S→ℝ) (k g : E→ℝ) (L : S→ℝ) (kp : ∀e,0≤k e)
    (child : ∀e,-(∑s,b e s*L s)≤g e) :
    (∑s,start s*L s)-(∑s,inventory start b k s*L s)≤∑e,k e*g e := by
  have eq : (∑s,inventory start b k s*L s)=(∑s,start s*L s)+∑e,k e*(∑s,b e s*L s) := by
    simp only [inventory,add_mul,sum_add_distrib,sum_mul,mul_sum]
    congr 1
    rw [sum_comm]
    apply sum_congr rfl;intro e _;apply sum_congr rfl;intro s _;ring
  rw [eq]
  have h := sum_le_sum (s:=univ) (fun e _ => mul_le_mul_of_nonneg_left (child e) (kp e))
  simp only [mul_neg,sum_neg_distrib] at h
  linarith

theorem floorClock (start : S→ℝ) (b : E→S→ℝ) (k g : E→ℝ) (L : S→ℝ) (kp : ∀e,0≤k e)
    (child : ∀e,-(∑s,b e s*L s)≤g e) (lp : ∀s,0≤L s) {C root : ℝ}
    (initial : ∑s,start s*L s=root) (terminal : ∀s,inventory start b k s≤C)
    (small : C*(∑s,L s)≤root/2) : root/2≤∑e,k e*g e := by
  have cap := sum_le_sum (s:=univ) (fun s _ => mul_le_mul_of_nonneg_right (terminal s) (lp s))
  rw [←mul_sum] at cap
  have time := mandatory start b k g L kp child
  linarith

/-- Physical stock equals a reserve and a scaled relaxed inventory, up to a
uniform tape error. This guarantees a complete next packet before probing it. -/
theorem available {physical seed main fluid δ C error : ℝ} (m : 0≤main)
    (approx : |physical-(seed+main*fluid)|≤error) (lower : -C*δ≤fluid)
    (reserve : (C+2)*δ*main≤seed) (accurate : error≤δ*main) : δ*main≤physical := by
  have h := (abs_le.mp approx).1
  nlinarith [mul_le_mul_of_nonneg_left lower m]

theorem cleanup (actual seed fluid : S→ℝ) {main δ C error : ℝ} (m : 0≤main)
    (approx : ∀s,|actual s-(seed s+main*fluid s)|≤error)
    (terminal : ∀s,fluid s≤C*δ) :
    (∑s,actual s)≤(∑s,seed s)+Fintype.card S*(main*(C*δ)+error) := by
  have each (s) : actual s≤seed s+(main*(C*δ)+error) := by
    have h := (abs_le.mp (approx s)).2
    linarith [mul_le_mul_of_nonneg_left (terminal s) m]
  simpa [sum_add_distrib,mul_add] using sum_le_sum (s:=univ) (fun s _ => each s)

#print axioms mismatch
#print axioms floorClock
#print axioms available
#print axioms cleanup
end QueryDiscount.PacketInventory
