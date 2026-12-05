import QueryCompoundPositiveScan
namespace QueryDiscount.Drift
open Finset
open scoped BigOperators

abbrev State := Bool × ℕ
def up (v : State) : State := (v.1,v.2+1)
def down (v : State) : State := if v.2=0 then (!v.1,1) else (v.1,v.2-1)

noncomputable def tilted (c a b : ℝ) (f : State→ℝ) (v : State) :=
  c*f v + a*f (up v) + b*f (down v)

noncomputable def walk (c a b l : ℝ) : ℕ→State→ℝ
  | 0,v => l^v.2
  | n+1,v => tilted c a b (walk c a b l n) v

theorem drift (c a b l : ℝ) (cp : 0≤c) (ap : 0≤a) (bp : 0≤b) (lp : 1<l)
    (norm : c+a+b=1) (push : a*l<b) :
    ∃C : ℝ,∀n v,walk c a b l n v≤l^v.2+C := by
  let h := c+a*l+b/l
  have pos : 0<l := by linarith
  have hp : 0≤h := by dsimp [h];positivity
  have hs : h<1 := by
    have e : h*l=c*l+a*l^2+b := by dsimp [h];field_simp <;> ring
    have dec := mul_pos (sub_pos.mpr lp) (sub_pos.mpr push)
    nlinarith [congrArg (fun x : ℝ => x*l) norm]
  let g := c+(a+b)*l
  let C := g/(1-h)
  have gp : 0≤g := by dsimp [g];positivity
  have CC : 0≤C := div_nonneg gp (by linarith)
  have CE : C*(1-h)=g := div_mul_cancel₀ _ (by linarith)
  have localStep (v : State) :
      tilted c a b (fun w => l^w.2) v ≤ h*l^v.2+C*(1-h) := by
    rcases v with ⟨sg,k⟩
    cases k with
    | zero =>
      simp [tilted,up,down,CE,g]
      nlinarith
    | succ k =>
      have e : tilted c a b (fun w => l^w.2) (sg,k+1)=h*l^(k+1) := by
        dsimp [tilted,up,down,h]
        rw [pow_succ,pow_succ]
        field_simp <;> ring
      rw [e,CE];linarith
  have H (n : ℕ) (v : State) : walk c a b l n v≤h^n*l^v.2+C*(1-h^n) := by
    induction n generalizing v with
    | zero => simp [walk]
    | succ n ih =>
      have bound := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih v) cp)
        (mul_le_mul_of_nonneg_left (ih (up v)) ap)) (mul_le_mul_of_nonneg_left (ih (down v)) bp)
      have normC := congrArg (fun w : ℝ => w*(C*(1-h^n))) norm
      have loc := mul_le_mul_of_nonneg_left (localStep v) (pow_nonneg hp n)
      unfold tilted at loc
      change c*walk c a b l n v+a*walk c a b l n (up v)+b*walk c a b l n (down v)≤_
      rw [pow_succ]
      nlinarith
  refine ⟨C,fun n v => (H n v).trans ?_⟩
  have h0 := pow_nonneg hp n
  have h1 := pow_le_one₀ hp hs.le (n:=n)
  have L := pow_nonneg pos.le v.2
  nlinarith [mul_nonneg (sub_nonneg.mpr h1) L,mul_nonneg CC h0]

noncomputable def factor (l : ℝ) (s : Bool) (v : State) : ℝ :=
  if s=v.1 then l^v.2 else (1/l)^v.2

theorem local_change (l : ℝ) (lp : 0<l) (s : Bool) (v : State) :
    factor l s (up v)=factor l s v*(if s=v.1 then l else 1/l) ∧
    factor l s (down v)=factor l s v*(if s=v.1 then 1/l else l) := by
  rcases v with ⟨sg,k⟩;cases k with
  | zero => cases s <;> cases sg <;> simp [factor,up,down]
  | succ k =>
    by_cases h : s=sg
    · simp [factor,up,down,h,pow_succ,lp.ne']
    · simp [factor,up,down,h,pow_succ,lp.ne'] <;> field_simp

noncomputable def likelihood (c d z l : ℝ) (s : Bool) : ℕ→State→ℝ
  | 0,_ => 1
  | n+1,v => c*likelihood c d z l s n v+
      d*z*(if s=v.1 then l else 1/l)*likelihood c d z l s n (up v)+
      d*(if s=v.1 then 1/l else l)*likelihood c d z l s n (down v)

theorem tilted_control (c d z l : ℝ) (cp : 0≤c) (dp : 0<d) (zp : 0<z) (lp : 1<l) (stable : z*l<1) :
    ∃C : ℝ,∀s n, likelihood c d z l s n (true,0)≤C*(c+d*z+d)^n := by
  let g := c+d*z+d
  have gp : 0<g := by dsimp [g];positivity
  let a := d*z/g
  let b := d/g
  let c' := c/g
  have ap : 0≤a := by dsimp [a];positivity
  have bp : 0≤b := by dsimp [b];positivity
  have cp' : 0≤c' := div_nonneg cp gp.le
  have norm : c'+a+b=1 := by dsimp [c',a,b,g];field_simp <;> ring
  have p : a*l<b := by dsimp [a,b];rw [div_mul_eq_mul_div,div_lt_div_iff_of_pos_right gp];nlinarith [mul_pos dp (sub_pos.mpr stable)]
  obtain ⟨C,dr⟩ := drift _ _ _ l cp' ap bp lp norm p
  have lpos : 0<l := by linarith
  have localBase (s) (v : State) : factor l s v≤l^v.2 := by
    unfold factor;split
    · exact le_rfl
    · apply pow_le_pow_left₀ (by positivity)
      apply (div_le_iff₀ lpos).2;nlinarith [sq_nonneg (l-1)]
  have compare (s : Bool) (n : ℕ) (v : State) :
      factor l s v * likelihood c d z l s n v ≤ g^n*walk c' a b l n v := by
    induction n generalizing v with
    | zero => simpa [walk,likelihood] using localBase s v
    | succ n ih =>
      obtain ⟨hu,hd⟩ := local_change l lpos s v
      have L := add_le_add (add_le_add (mul_le_mul_of_nonneg_left (ih v) cp)
        (mul_le_mul_of_nonneg_left (ih (up v)) (mul_nonneg dp.le zp.le)))
        (mul_le_mul_of_nonneg_left (ih (down v)) dp.le)
      rw [hu,hd] at L
      have gc : g*c'=c := by dsimp [c'];field_simp
      have ga : g*a=d*z := by dsimp [a];field_simp
      have gb : g*b=d := by dsimp [b];field_simp
      simp only [likelihood,walk,tilted,pow_succ]
      nlinarith [congrArg (fun u : ℝ => g^n*u*(walk c' a b l n v)) gc,
        congrArg (fun u : ℝ => g^n*u*(walk c' a b l n (up v))) ga,
        congrArg (fun u : ℝ => g^n*u*(walk c' a b l n (down v))) gb]
  refine ⟨1+C,fun s n => ?_⟩
  have x := (compare s n (true,0)).trans (mul_le_mul_of_nonneg_left (dr n (true,0)) (pow_nonneg gp.le _))
  simpa [factor,g,mul_comm] using x

#print axioms drift
#print axioms tilted_control
end QueryDiscount.Drift
