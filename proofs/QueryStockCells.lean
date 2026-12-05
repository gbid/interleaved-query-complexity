import QueryWidthCoefficient
namespace QueryDiscount.StockCells
open Finset

/-- Coordinate and total tests must preserve both closed inequalities because
a legal move and an optional terminal use different sides of hyperplanes. -/
def SameCell (x y : ℝ) : Prop :=
  ∀ k : ℤ, ((k:ℝ)≤x ↔ (k:ℝ)≤y) ∧ (x≤(k:ℝ) ↔ y≤(k:ℝ))

theorem openCell {x y : ℝ} (a : ℤ) (xl : (a:ℝ)<x) (xh : x<(a:ℝ)+1)
    (yl : (a:ℝ)<y) (yh : y<(a:ℝ)+1) : SameCell x y := by
  intro k
  by_cases low : k≤a
  · have h : (k:ℝ)≤(a:ℝ) := by exact_mod_cast low
    constructor <;> constructor <;> intro _ <;> linarith
  · have h : a+1≤k := by omega
    have hc : (a:ℝ)+1≤(k:ℝ) := by exact_mod_cast h
    constructor <;> constructor <;> intro _ <;> linarith

theorem addInteger {x y : ℝ} (h : SameCell x y) (a : ℤ) :
    SameCell ((a:ℝ)+x) ((a:ℝ)+y) := by
  intro k
  have hc := h (k-a)
  push_cast at hc
  constructor
  · simpa only [sub_le_iff_le_add,add_comm] using hc.1
  · simpa only [le_sub_iff_add_le,add_comm] using hc.2

/-- A nonempty fractional-sum cell always has an integer or half-integer
representative strictly between zero and the number of positive coordinates. -/
theorem halfRepresentative {x : ℝ} {m : ℕ} (xp : 0<x) (xm : x<(m:ℝ)) :
    ∃ k : ℤ, 0<k ∧ k<2*(m:ℤ) ∧ SameCell x ((k:ℝ)/2) := by
  let a := ⌊x⌋
  have al : (a:ℝ)≤x := Int.floor_le x
  have ah : x<(a:ℝ)+1 := Int.lt_floor_add_one x
  by_cases eq : (a:ℝ)=x
  · have ap : (0:ℤ)<a := by exact_mod_cast (show (0:ℝ)<a by linarith)
    have am : a<(m:ℤ) := by exact_mod_cast (show (a:ℝ)<m by linarith)
    refine ⟨2*a,by omega,by omega,?_⟩
    intro k;push_cast;rw [←eq];simp
  · have ap : (0:ℤ)≤a := Int.floor_nonneg.mpr xp.le
    have am : a<(m:ℤ) := by exact_mod_cast al.trans_lt xm
    refine ⟨2*a+1,by omega,by omega,?_⟩
    apply openCell a (lt_of_le_of_ne al eq) ah <;> push_cast <;> linarith

/-- Completeness of the finite stock search on each set of positive fractional
coordinates. Give all those coordinates a common rational value without
changing any individual lattice comparison or any total-stock comparison. -/
theorem equalize {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι→ℝ)
    (fp : ∀ i, 0<f i) (fl : ∀ i, f i<1) :
    ∃ k : ℤ, 0<k ∧ k<2*(Fintype.card ι:ℤ) ∧
      (∀ i, SameCell (f i) ((k:ℝ)/(2*Fintype.card ι))) ∧
      SameCell (∑ i,f i) (∑ _i : ι,(k:ℝ)/(2*Fintype.card ι)) := by
  have sp : 0<∑ i,f i := Finset.sum_pos (fun i _ => fp i) univ_nonempty
  have sl : (∑ i,f i)<(Fintype.card ι:ℝ) := by
    simpa using Finset.sum_lt_sum_of_nonempty univ_nonempty (fun i _ => fl i)
  obtain ⟨k,kp,km,cell⟩ := halfRepresentative sp sl
  have cp : (0:ℝ)<Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have kr : (k:ℝ)<2*(Fintype.card ι:ℝ) := by exact_mod_cast km
  have kpos : (0:ℝ)<k := by exact_mod_cast kp
  refine ⟨k,kp,km,fun i => openCell 0 (by simpa using fp i)
    (by simpa using fl i) (by push_cast;positivity)
    (by push_cast;rw [zero_add,div_lt_one (by positivity)];exact kr),?_⟩
  have eq : (∑ _i : ι,(k:ℝ)/(2*Fintype.card ι))=(k:ℝ)/2 := by
    simp only [sum_const,card_univ,nsmul_eq_mul];field_simp
  simpa only [eq] using cell

/-- Shortening the comparison clock supplies a deterministic positive-tail
shift, even at unbounded margins. u and v are its two standard deviations. -/
theorem clockRatio {u v T : ℝ} (vp : 0<v) (vu : v≤u) (up : u^2≤T) :
    (u^2-v^2)/(2*T) ≤ u/v-1 := by
  have tp : 0<T := lt_of_lt_of_le (sq_pos_of_pos (vp.trans_le vu)) up
  have hb : v*(u+v)≤2*T := by
    nlinarith only [up,mul_le_mul_of_nonneg_right vu (vp.trans_le vu).le,
      mul_le_mul_of_nonneg_left vu vp.le]
  rw [le_sub_iff_add_le,le_div_iff₀ vp]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr vu)]

#print axioms openCell
#print axioms addInteger
#print axioms halfRepresentative
#print axioms equalize
#print axioms clockRatio
end QueryDiscount.StockCells
