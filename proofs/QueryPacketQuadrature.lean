import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import QueryPacketInventory

namespace QueryDiscount.PacketQuadrature
open Finset MeasureTheory
abbrev Law := ProbabilityMeasure ℝ

def Good (f : ℝ→ℝ) := Monotone f ∧ ∀x,0≤f x ∧ f x≤1

noncomputable def avg (p : Law) (f : ℝ→ℝ) (x : ℝ) :=
  ∫z,f (x-z) ∂(p : Measure ℝ)

private theorem integ (p : Law) {f : ℝ→ℝ} (good : Good f) (x : ℝ) :
    Integrable (fun z => f (x-z)) (p : Measure ℝ) := by
  apply (integrable_const (1:ℝ)).mono'
  · exact (good.1.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall (fun z => by simpa [Real.norm_eq_abs,abs_of_nonneg (good.2 (x-z)).1] using (good.2 (x-z)).2)

private theorem goodAverage (p : Law) {f : ℝ→ℝ} (good : Good f) : Good (avg p f) := by
  constructor
  · intro x y le
    exact integral_mono (integ p good x) (integ p good y) (fun z => good.1 (by linarith))
  · intro x
    refine ⟨integral_nonneg (fun z => (good.2 (x-z)).1),?_⟩
    simpa [avg] using integral_mono (integ p good x) (integrable_const (1:ℝ)) (fun z => (good.2 (x-z)).2)

noncomputable def stop (enable : Bool) (x : ℝ) : ℝ := if enable=true ∧ 0≤x then 1 else 0
private theorem goodStop (enable) : Good (stop enable) := by
  constructor
  · intro x y le;unfold stop;split_ifs <;> grind
  · intro x;unfold stop;split_ifs <;> norm_num

inductive Game : ℕ→Type where
  | halt (n : ℕ) (enabled : Bool) : Game n
  | next {n : ℕ} (enabled : Bool) (k : ℕ) (p : Bool→Fin (k+1)→Law) (child : Fin (k+1)→Game n) : Game (n+1)

noncomputable def value (b : Bool) : {n : ℕ}→Game n→ℝ→ℝ
  | _,.halt _ enabled,x => stop enabled x
  | _,.next enabled _ p child,x => max (stop enabled x) (univ.sup' univ_nonempty (fun j => avg (p b j) (value b (child j)) x))

theorem goodValue (b : Bool) {n : ℕ} (G : Game n) : Good (value b G) := by
  induction G with
  | halt _ enabled => exact goodStop enabled
  | next enabled k p child ih =>
    have hh j := goodAverage (p b j) (ih j)
    constructor
    · intro x y xy
      apply max_le_max ((goodStop enabled).1 xy)
      apply sup'_le;intro j _
      exact ((hh j).1 xy).trans (le_sup' (s:=univ) (fun k => avg (p b k) (value b (child k)) y) (mem_univ j))
    · intro x
      exact ⟨((goodStop enabled).2 x).1.trans (le_max_left ..),max_le ((goodStop enabled).2 x).2
        (sup'_le _ _ (fun j _ => ((hh j).2 x).2))⟩

def close (b b' : Bool) (u ε : ℝ) : {n : ℕ}→Game n→Prop
  | _,.halt .. => True
  | _,.next _ _ p child => (∀j f,Good f → ∀x,avg (p b j) f x≤avg (p b' j) f (x+u)+ε) ∧
      ∀j,close b b' u ε (child j)

/-- Horizontal scalar rounding and vertical quadrature errors propagate
through all adaptive choices and optional stopping, including atomic laws. -/
theorem compare (b b' : Bool) {u ε : ℝ} (up : 0≤u) (ep : 0≤ε) {n : ℕ} (G : Game n)
    (ok : close b b' u ε G) (x : ℝ) :
    value b G x≤value b' G (x+n*u)+n*ε := by
  induction G generalizing x with
  | halt n enabled =>
    have le := (goodStop enabled).1 (show x≤x+n*u by exact le_add_of_nonneg_right (by positivity))
    exact le.trans (le_add_of_nonneg_right (by positivity))
  | @next n enabled k p child ih =>
    let y := x+(n+1:ℕ)*u
    let V := value b' (Game.next enabled k p child) y
    have sn : 0≤(n+1:ℕ)*ε := by positivity
    apply max_le
    · have h := (goodStop enabled).1 (show x≤y by dsimp [y];exact le_add_of_nonneg_right (by positivity))
      exact h.trans ((le_max_left ..).trans (le_add_of_nonneg_right sn))
    · apply sup'_le;intro j _
      have h := ok.1 j _ (goodValue b (child j)) x
      have ifn := integ (p b' j) (goodValue b (child j)) (x+u)
      have ign := integ (p b' j) (goodValue b' (child j)) y
      have pt (z : ℝ) : value b (child j) (x+u-z)≤value b' (child j) (y-z)+n*ε := by
        have h := ih j (ok.2 j) (x+u-z)
        have eq : x+u-z+n*u=y-z := by dsimp [y];push_cast;ring
        rwa [eq] at h
      have integUpper := integral_mono ifn (ign.add (integrable_const (n*ε))) pt
      simp only [Pi.add_apply] at integUpper
      rw [integral_add ign (integrable_const (n*ε))] at integUpper
      simp only [integral_const,probReal_univ,one_smul] at integUpper
      have lower : avg (p b' j) (value b' (child j)) y≤V := (le_sup' (s:=univ) (fun k => avg (p b' k) (value b' (child k)) y) (mem_univ j)).trans (le_max_right ..)
      change _≤V+(n+1:ℕ)*ε
      change avg (p b' j) (value b (child j)) (x+u)≤avg (p b' j) (value b' (child j)) y+n*ε at integUpper
      push_cast;linarith

#print axioms goodValue
#print axioms compare
end QueryDiscount.PacketQuadrature
