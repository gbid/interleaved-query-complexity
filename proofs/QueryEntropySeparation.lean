import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Tactic

namespace QueryDiscount.EntropySeparation
open Set

/-- A one-row closed work/entropy epigraph is determined by finite nonnegative
prices, including at the upper endpoint of its work domain. -/
theorem separate (S : Set (ℝ×ℝ)) (cv : Convex ℝ S) (cl : IsClosed S)
    (base : (0,0)∈S) (down : ∀u : ℝ,0≤u → (-u,0)∈S)
    (up : ∀u : ℝ,0≤u → (0,u)∈S) (cost : ∀p∈S,0≤p.2)
    (t c : ℝ) (out : (t,c)∉S) :
    ∃s : ℝ,0≤s ∧ ∃v : ℝ, (∀p∈S,s*p.1-p.2≤v) ∧ v<s*t-c := by
  obtain ⟨f,u,below,above⟩ := geometric_hahn_banach_closed_point cv cl out
  let a := f (1,0)
  let d := f (0,1)
  have eq (w k : ℝ) : f (w,k)=a*w+d*k := by
    have split : (w,k)=w • (1,0)+k • (0,1) := by ext <;> simp
    rw [split,map_add,map_smul,map_smul]
    change w*a+k*d=a*w+d*k
    ring
  have pos : 0<u := by simpa [eq] using below (0,0) base
  have ap : 0≤a := by
    by_contra! neg
    let x := (u+1)/(-a)
    have xp : 0≤x := div_nonneg (by linarith) (by linarith)
    have id : x*(-a)=u+1 := div_mul_cancel₀ _ (by linarith)
    have bad := below (-x,0) (down x xp)
    rw [eq] at bad
    nlinarith
  have dn : d≤0 := by
    by_contra! high
    let x := (u+1)/d
    have xp : 0≤x := div_nonneg (by linarith) high.le
    have id : x*d=u+1 := div_mul_cancel₀ _ high.ne'
    have bad := below (0,x) (up x xp)
    rw [eq] at bad
    nlinarith
  rw [eq] at above
  let e := (a*t+d*c-u)/(2*(|c|+1))
  have den : 0<2*(|c|+1) := by linarith [abs_nonneg c]
  have ep : 0<e := div_pos (by linarith) den
  have ed : e*(2*(|c|+1))=a*t+d*c-u := div_mul_cancel₀ _ den.ne'
  have gap : u<a*t+(d-e)*c := by
    nlinarith [mul_le_mul_of_nonneg_left (le_abs_self c) ep.le,mul_nonneg ep.le (abs_nonneg c)]
  have bp : 0<e-d := by linarith
  refine ⟨a/(e-d),div_nonneg ap bp.le,u/(e-d),?_,?_⟩
  · rintro ⟨w,k⟩ hk
    have b := below (w,k) hk
    rw [eq] at b
    have kp : 0≤k := cost _ hk
    change a/(e-d)*w-k≤u/(e-d)
    apply (le_div_iff₀ bp).mpr
    rw [sub_mul,div_mul_eq_mul_div,div_mul_cancel₀ _ bp.ne']
    nlinarith [mul_nonneg ep.le kp]
  · rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ bp).mpr
    rw [sub_mul,div_mul_cancel₀ _ bp.ne']
    linarith

#print axioms separate
end QueryDiscount.EntropySeparation
