import QueryVarianceGain

namespace QueryDiscount.VarianceTaylor
open Finset MeasureTheory
open scoped BigOperators

/-- Each layer can have its own outcome-dependent time change. The Boolean flag
marks a physical step whose local time label was lost to a suboptimal query. -/
inductive Walk : ℕ → Type where
  | endPoint : Walk 0
  | step {n : ℕ} (p dt dx : Bool→ℝ) (bad : Bool) (next : Bool→Walk n) : Walk (n+1)

def terminal (u : ℝ→ℝ→ℝ) : {n : ℕ} → Walk n → ℝ → ℝ → ℝ
  | _,.endPoint,t,x => u t x
  | _,.step p dt dx _ next,t,x => ∑i,p i*terminal u (next i) (t+dt i) (x+dx i)

structure Data where
  u : ℝ→ℝ→ℝ
  time : ℝ→ℝ→ℝ
  space : ℝ→ℝ→ℝ
  curvature : ℝ→ℝ→ℝ
  a : ℝ
  b : ℝ
  remainder : ℝ
  exception : ℝ

def allowed (D : Data) : {n : ℕ} → Walk n → ℝ → ℝ → ℕ → Prop
  | _,.endPoint,_,_,_ => True
  | _,.step p dt dx bad next,t,x,B =>
    let d := -(∑i,p i*dt i)
    let v := ∑i,p i*(dx i)^2
    let j := if bad then 1 else 0
    (∀i,0≤p i) ∧ (∑i,p i)=1 ∧ (∑i,p i*dx i)=0 ∧ j≤B ∧
    (∀i,D.u (t+dt i) (x+dx i)≤D.u t x+D.time t x*dt i+D.space t x*dx i+D.curvature t x/2*(dx i)^2+D.remainder) ∧
    (if bad then -d*D.time t x+v*D.curvature t x/2≤D.exception else
       0≤d ∧ D.a*d≤v ∧ v≤D.b*d ∧ 2*D.time t x=max (D.a*D.curvature t x) (D.b*D.curvature t x)) ∧
    ∀i,allowed D (next i) (t+dt i) (x+dx i) (B-j)

/-- Sum the heat-equation Taylor comparison over an arbitrary branching
schedule with a pathwise exceptional-step bound. -/
theorem upper (D : Data) (pen : 0≤D.exception) {n : ℕ} (T : Walk n) (t x : ℝ) (B : ℕ)
    (ok : allowed D T t x B) : terminal D.u T t x ≤ D.u t x+n*D.remainder+B*D.exception := by
  induction T generalizing t x B with
  | endPoint => simpa [terminal] using mul_nonneg (Nat.cast_nonneg B) pen
  | @step n p dt dx bad next ih =>
    let d := -(∑i,p i*dt i)
    let v := ∑i,p i*(dx i)^2
    let j : ℕ := if bad then 1 else 0
    obtain ⟨pn,norm,cent,budget,taylor,clock,kids⟩ := ok
    have coeff : -d*D.time t x+v*D.curvature t x/2≤j*D.exception := by
      cases bad
      · change 0≤d ∧ D.a*d≤v ∧ v≤D.b*d ∧ _ at clock
        obtain ⟨dz,lo,hi,PDE⟩ := clock
        have h := VarianceGain.timeBound (curvature:=D.curvature t x) lo hi dz
        rw [←PDE] at h
        change _≤(0:ℕ)*D.exception
        push_cast
        nlinarith
      · simpa [j,d,v] using clock
    have point (i) : terminal D.u (next i) (t+dt i) (x+dx i)≤
        (D.u t x+D.time t x*dt i+D.space t x*dx i+D.curvature t x/2*(dx i)^2+D.remainder)+n*D.remainder+(B-j:ℕ)*D.exception := by
      have h := ih i _ _ (B-j) (kids i)
      linarith only [h,taylor i]
    have stage := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (point i) (pn i))
    change (∑i,p i*terminal D.u (next i) (t+dt i) (x+dx i))≤_
    apply stage.trans
    have update (i : Bool) :
        p i*((D.u t x+D.time t x*dt i+D.space t x*dx i+D.curvature t x/2*(dx i)^2+D.remainder)+n*D.remainder+(B-j:ℕ)*D.exception)=
        p i*(D.u t x+(n+1)*D.remainder+(B-j:ℕ)*D.exception)+D.time t x*(p i*dt i)+D.space t x*(p i*dx i)+D.curvature t x/2*(p i*(dx i)^2) := by ring
    simp_rw [update,sum_add_distrib,←mul_sum,←sum_mul,norm,cent,one_mul,mul_zero,add_zero]
    have count : ((B-j:ℕ):ℝ)=B-j := Nat.cast_sub budget
    push_cast
    rw [count]
    change (- -(∑i,p i*dt i))*D.time t x+(∑i,p i*(dx i)^2)*D.curvature t x/2≤j*D.exception at coeff
    nlinarith only [coeff]

#print axioms upper
end QueryDiscount.VarianceTaylor
