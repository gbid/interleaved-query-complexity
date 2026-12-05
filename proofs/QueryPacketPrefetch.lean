import QueryPacketInventory

namespace QueryDiscount.PacketPrefetch
open Finset
open scoped BigOperators

/-- Precharging whole blocks changes the count on each individual tape by
less than one block and adds at most one block count per tape. -/
theorem counts {E : Type} [Fintype E] (used : E→ℕ) {b : ℕ} (pos : 0<b) :
    (∀e,used e≤b*((used e+b-1)/b) ∧ b*((used e+b-1)/b)<used e+b) ∧
    b*(∑e,(used e+b-1)/b)≤(∑e,used e)+Fintype.card E*b := by
  have one (u : ℕ) : u≤b*((u+b-1)/b) ∧ b*((u+b-1)/b)<u+b := by
    have d := Nat.mod_add_div (u+b-1) b
    have r := Nat.mod_lt (u+b-1) pos
    omega
  refine ⟨fun e => one (used e),?_⟩
  rw [mul_sum]
  have h := sum_le_sum (s:=univ) (fun e _ => ((one (used e)).2).le)
  simpa [sum_add_distrib] using h

/-- The selected partial packet can depend arbitrarily on the full schedule.
If the cumulative remainder crosses d times the threshold, some charged
packet on at least one tape has a prefix of at least half the threshold. -/
theorem selectedRemainder {E J : Type} [Fintype E] (f : E→ℝ) (choice : E→J)
    (prefixMax : E→J→ℝ) {u : ℝ} (tail : ∀e,|f e|≤2*prefixMax e (choice e))
    (cross : 2*Fintype.card E*u < |∑e,f e|) : ∃e j,u<prefixMax e j := by
  by_contra! h
  have each (e) : |f e|≤2*u := (tail e).trans (by linarith [h e (choice e)])
  have all := (Finset.abs_sum_le_sum_abs ..).trans (sum_le_sum (s:=univ) (fun e _ => each e))
  simp only [sum_const,card_univ,nsmul_eq_mul] at all
  nlinarith only [all,cross]

/-- Fourth-moment union bound on candidate packet prefixes without assuming
independence between the bad event and the packet selected by the policy. -/
theorem unionFourth {Ω E J : Type} [Fintype Ω] [Fintype E] [Fintype J] (p : Ω→ℝ)
    (pp : ∀o,0≤p o) (bad : Ω→Prop) [DecidablePred bad] (f : Ω→E→J→ℝ) {u V : ℝ} (up : 0<u)
    (witness : ∀o,bad o→∃e j,u≤|f o e j|) (moment : ∀e j,(∑o,p o*(f o e j)^4)≤V) :
    (∑o,if bad o then p o else 0)≤Fintype.card E*Fintype.card J*V/u^4 := by
  classical
  apply (le_div_iff₀ (pow_pos up 4)).mpr
  rw [sum_mul]
  have nn (o e j) : 0≤p o*(f o e j)^4 := mul_nonneg (pp o) (by positivity)
  have line (o) : (if bad o then p o else 0)*u^4≤∑e,∑j,p o*(f o e j)^4 := by
    by_cases h : bad o
    · obtain ⟨e,j,hit⟩ := witness o h
      simp only [h,ite_true]
      have h4 : u^4≤(f o e j)^4 := by
        have pow := pow_le_pow_left₀ up.le hit 4
        rcases le_total 0 (f o e j) with z|z
        · simpa [abs_of_nonneg z] using pow
        · rw [abs_of_nonpos z] at pow
          nlinarith only [pow]
      have inside := single_le_sum (s:=univ) (f:=fun i => p o*(f o e i)^4) (fun i _ => nn o e i) (mem_univ j)
      have outside := single_le_sum (s:=univ) (f:=fun k => ∑i,p o*(f o k i)^4) (fun k _ => sum_nonneg (fun i _ => nn o k i)) (mem_univ e)
      exact (mul_le_mul_of_nonneg_left h4 (pp o)).trans (inside.trans outside)
    · simp only [h,ite_false,zero_mul];exact sum_nonneg (fun e _ => sum_nonneg (fun j _ => nn o e j))
  apply (sum_le_sum (s:=univ) (fun o _ => line o)).trans
  rw [sum_comm]
  calc
    _ ≤ ∑_ : E,∑_ : J,V := by
      apply sum_le_sum;intro e _;rw [sum_comm];exact sum_le_sum (fun j _ => moment e j)
    _ = _ := by simp;ring

#print axioms counts
#print axioms selectedRemainder
#print axioms unionFourth
end QueryDiscount.PacketPrefetch
