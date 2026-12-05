import QueryPlantIid
import QueryAdaptiveTilt
namespace QueryDiscount.Plant
open Finset Filter
open scoped BigOperators Topology
def ticket (q : ℝ) (r : R) := q^(template r)
def total (q : ℝ) := ∑r,ticket q r
noncomputable def duration (q : ℝ) := 2+2*q/(1+q)
noncomputable def row (q : ℝ) (r : R) := ticket q r/total q
noncomputable def entropy (q : ℝ) := ∑r,row q r*Real.log (row q r/(1/8))
noncomputable def base (q : ℝ) := Real.exp (-Real.log q*duration q)*hardMoment (Real.log q)
theorem profile : ∀r : R,template r=(![2,2,3,3,3,3,4,4] : R→ℕ) r := by decide
theorem total_formula (q : ℝ) : total q=2*q^2*(1+q)^2 := by norm_num [total,ticket,R,Fin.sum_univ_succ,profile];ring
theorem total_pos {q : ℝ} (qp : 0<q) : 0<total q := by rw [total_formula];positivity
theorem row_pos {q : ℝ} (qp : 0<q) (r) : 0<row q r := div_pos (pow_pos qp _) (total_pos qp)
theorem row_sum {q : ℝ} (qp : 0<q) : ∑r,row q r=1 := by unfold row;rw [←sum_div];exact div_self (total_pos qp).ne'
theorem row_mean {q : ℝ} (qp : 0<q) : ∑r,row q r*(template r:ℝ)=duration q := by
  have num : (∑r,ticket q r*(template r:ℝ))=4*q^2+12*q^3+8*q^4 := by norm_num [ticket,R,Fin.sum_univ_succ,profile];ring
  simp_rw [row,div_mul_eq_mul_div,←sum_div,num,total_formula,duration]
  field_simp;ring
theorem hard_formula {q : ℝ} (qp : 0<q) : hardMoment (Real.log q)=total q/8 := by
  unfold hardMoment total ticket
  simp_rw [Real.exp_mul,Real.exp_log qp,Real.rpow_natCast]
theorem base_pos {q : ℝ} (qp : 0<q) : 0<base q := by rw [base,hard_formula qp];positivity [total_pos qp]
theorem entropy_base {q : ℝ} (qp : 0<q) : entropy q= -Real.log (base q) := by
  have tp := total_pos qp
  have one (r) : Real.log (row q r/(1/8))=(template r:ℝ)*Real.log q-Real.log (total q/8) := by
    rw [row,ticket,Real.log_div (div_pos (pow_pos qp _) tp).ne' (by norm_num),Real.log_div (pow_pos qp _).ne' tp.ne',
      Real.log_pow,Real.log_div tp.ne' (by norm_num),Real.log_div (by norm_num) (by norm_num),Real.log_one];ring
  unfold entropy;simp_rw [one,mul_sub,sum_sub_distrib,←mul_assoc,←sum_mul,row_mean qp,row_sum qp,one_mul]
  rw [base,hard_formula qp,Real.log_mul (Real.exp_pos _).ne' (div_pos tp (by norm_num)).ne',Real.log_exp];ring
theorem duration_strict {q v : ℝ} (qp : 0<q) (lt : q<v) : duration q<duration v := by
  unfold duration;rw [add_lt_add_iff_left];apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr;nlinarith
theorem entropy_cont {q : ℝ} (qp : 0<q) : ContinuousAt entropy q := by
  unfold entropy row ticket; simp_rw [total_formula];fun_prop (disch := positivity)
theorem selected_tilt {q K : ℝ} (qp : 0<q) (above : entropy q<K) :
    ∃v : ℝ,q<v ∧ entropy v<K := by
  have close := (entropy_cont qp).tendsto.eventually_lt_const above
  obtain ⟨v,hv,fl⟩ := ((close.filter_mono nhdsWithin_le_nhds).and (show ∀ᶠ v in 𝓝[>] q,q<v from self_mem_nhdsWithin)).exists
  exact ⟨v,fl,hv⟩
def nested (D : Type) : (n : ℕ)→Adaptive.Word D n≃(Fin n→D)
  | 0 => ⟨fun _ => Fin.elim0,fun _ => (),fun _ => rfl,fun _ => funext (fun i => Fin.elim0 i)⟩
  | n+1 => ((Equiv.refl D).prodCongr (nested D n)).trans (Fin.consEquiv (fun _ => D))
def serial : (n : ℕ)→Adaptive.Plan R Unit n
  | 0 => .stop
  | n+1 => .step () (fun _ => serial n)
theorem load (n : ℕ) (w : Adaptive.Word R n) :
    Adaptive.payoff (fun _ : Unit => fun r => (template r:ℝ)) (serial n) w =
      ∑i,((template (nested R n w i)):ℝ) := by
  induction n with
  | zero => simp [serial,Adaptive.payoff]
  | succ n ih =>
    rw [Fin.sum_univ_succ];change (template w.1:ℝ)+_=(template w.1:ℝ)+_
    exact congrArg ((template w.1:ℝ)+·) (ih w.2)
theorem fair_weight (n : ℕ) (w : Adaptive.Word R n) :
    Adaptive.weight (fun _ : Unit => fun _ : R => (1/8:ℝ)) (serial n) w=(1/8:ℝ)^n := by
  induction n with
  | zero => simp [serial,Adaptive.weight]
  | succ n ih => change (1/8:ℝ)*_= _;rw [ih w.2,pow_succ];ring
theorem tail_rewrite (n : ℕ) {t : ℝ} (tp : 0≤t) :
    tail n ⌊t*n⌋₊=∑w : Adaptive.Word R n,if t*n<Adaptive.payoff (fun _ : Unit => fun r => (template r:ℝ)) (serial n) w
      then Adaptive.weight (fun _ : Unit => fun _ : R => (1/8:ℝ)) (serial n) w else 0 := by
  rw [←template_tail, fair,←(nested R n).sum_comp (fun a : Fin n→R => if ⌊t*n⌋₊<∑i,template (a i) then (1:ℝ) else 0),sum_div]
  apply sum_congr rfl;intro w _
  rw [load,fair_weight]
  have eq : ⌊t*n⌋₊<∑i,template (nested R n w i) ↔ t*n<∑i,(template (nested R n w i):ℝ) := by
    rw [←Nat.cast_sum,Nat.floor_lt (mul_nonneg tp (Nat.cast_nonneg _))]
  by_cases f : ⌊t*n⌋₊<∑i,template (nested R n w i)
  · rw [if_pos f,if_pos (eq.mp f)];simp [R,one_div]
  · rw [if_neg f,if_neg (fun h => f (eq.mpr h)),zero_div]
theorem tail_lower {q K : ℝ} (qp : 0<q) (above : entropy q<K) :
    ∀ᶠ n : ℕ in atTop,(1/2:ℝ)*Real.exp (-K*n)≤tail n ⌊duration q*n⌋₊ := by
  obtain ⟨v,larger,small⟩ := selected_tilt qp above
  have vp := qp.trans larger
  obtain ⟨a,b,ap,as_,bp,bs,est⟩ := Adaptive.sequential_converse (A:=Unit) (fun _ : R => (1/8:ℝ)) (fun _ => row v)
    (fun _ r => (template r:ℝ)) (fun _ => by norm_num) (fun _ => row_pos vp) (fun _ => row_sum vp) (duration q) K
    (fun _ => (duration_strict qp larger).trans_eq (row_mean vp).symm) (fun _ => small)
  have ah := (tendsto_pow_atTop_nhds_zero_of_lt_one ap as_).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  have bh := (tendsto_pow_atTop_nhds_zero_of_lt_one bp bs).eventually_lt_const (by norm_num : (0:ℝ)<1/4)
  filter_upwards [ah,bh] with n aN bN
  rw [tail_rewrite n (by unfold duration;positivity : 0≤duration q)]
  exact (mul_le_mul_of_nonneg_right (by linarith : (1/2:ℝ)≤1-a^n-b^n) (Real.exp_nonneg _)).trans (est n (serial n))
#print axioms tail_lower
end QueryDiscount.Plant
