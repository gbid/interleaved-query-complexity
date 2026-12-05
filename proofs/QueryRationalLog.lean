import QueryLocalCooling
namespace QueryDiscount.RationalLog

def scale : ℕ := 10^26
def ticks : ℕ := 10^8
def period : ℕ := 2^36

def squares (a : ℕ) : ℕ→ℕ
  | 0 => a
  | n+1 => let b := squares a n; b*b/scale

structure Claim where
  num : ℕ
  den : ℕ
  tick : ℤ
  seed : ℕ
deriving Repr, DecidableEq, Inhabited

def valid (v : Claim) : Bool := decide (
  0<v.num ∧ 0<v.den ∧
  ((v.seed*ticks*period:ℕ):ℤ) ≤ (scale:ℤ)*((ticks*period:ℕ)+v.tick) ∧
  v.num*scale ≤ v.den*squares v.seed 36)

theorem power_bound (a : ℕ) (u : ℝ) (start : (a:ℝ)/scale≤Real.exp u) (n) :
    (squares a n:ℝ)/scale ≤ Real.exp ((2:ℝ)^n*u) := by
  induction n with
  | zero => simpa [squares] using start
  | succ n ih =>
    have sp : (0:ℝ)<scale := by norm_num [scale]
    have hn := Nat.div_mul_le_self (squares a n*squares a n) scale
    have H : ((squares a (n+1):ℕ):ℝ)*scale≤(squares a n:ℝ)*squares a n := by exact_mod_cast hn
    have left : (squares a (n+1):ℝ)/scale ≤ ((squares a n:ℝ)/scale)^2 := by
      field_simp [sp.ne'];nlinarith
    have mp := mul_self_le_mul_self (show 0≤(squares a n:ℝ)/scale by positivity) ih
    rw [←Real.exp_add] at mp
    apply left.trans;rw [sq]
    convert mp using 2;rw [pow_succ];ring

theorem sound (v : Claim) (h : valid v=true) :
    Real.log ((v.num:ℝ)/v.den) ≤ (v.tick:ℝ)/ticks := by
  simp only [valid,decide_eq_true_eq] at h
  obtain ⟨pn,pd,init,finish⟩ := h
  have P : (0:ℝ)<period := by norm_num [period]
  have T : (0:ℝ)<ticks := by norm_num [ticks]
  have S : (0:ℝ)<scale := by norm_num [scale]
  have I : (v.seed:ℝ)*ticks*period ≤ (scale:ℝ)*((ticks:ℝ)*period+v.tick) := by exact_mod_cast init
  have start : (v.seed:ℝ)/scale ≤ ((v.tick:ℝ)/ticks/period)+1 := by
    field_simp [P.ne',T.ne',S.ne'];nlinarith
  have last : (v.num:ℝ)*scale ≤ (v.den:ℝ)*(squares v.seed 36:ℝ) := by exact_mod_cast finish
  have cmp : (v.num:ℝ)/v.den ≤ (squares v.seed 36:ℝ)/scale :=
    (div_le_div_iff₀ (by exact_mod_cast pd) S).2 (by linarith)
  have e := cmp.trans (power_bound v.seed _ (start.trans (Real.add_one_le_exp _)) 36)
  have eq : (2:ℝ)^36*((v.tick:ℝ)/ticks/period)=(v.tick:ℝ)/ticks := by
    norm_num [period];ring
  rw [eq] at e
  exact (Real.log_le_iff_le_exp (div_pos (by exact_mod_cast pn) (by exact_mod_cast pd))).mpr e
#print axioms sound
end QueryDiscount.RationalLog
