import QueryBooleanGadget
import QuerySequentialFailure
namespace QueryDiscount.BooleanGadget
noncomputable section
open Finset
open scoped BigOperators
def big : ℕ := 2^142
def den : ℕ := big^2
def evenNum : ℕ := 2*(big-1)
def bias : ℝ := (big:ℝ)⁻¹
def ε : ℝ := evenNum/(den:ℝ)
def factor (x : Input) : ℕ := if x 0 then 5 else if x 3 then 4 else 1
def key (x : Input) := (cat x,odd x)
def bern (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def massNum (x : Input) := factor x*(if x 1 then 1 else big-1)*(if x 2 then big-1 else 1)
def within (x : Input) : ℝ := massNum x/(5*(den:ℝ))
def parityNum (b : Bool) := if b then den-evenNum else evenNum
def parityMass (b : Bool) : ℝ := parityNum b/(den:ℝ)
def law (v : Fin 3→ℝ) (x : Input) := v (cat x)*within x
def μ := law Tagged.base
def ν (r : Bool) := law (Tagged.altered r)
theorem posε : 0<ε := by norm_num [ε,evenNum,den,big]
theorem smallε : ε<1/1000 := by norm_num [ε,evenNum,den,big]
theorem inner_pos (x) : 0<within x := by
  have positive : ∀y,0<massNum y := by decide
  unfold within;apply div_pos (by exact_mod_cast positive x);norm_num [den,big]
theorem independent_bits (x : Input) : μ x =
    bern (5/21) (x 0)*bern bias (x 1)*bern (1-bias) (x 2)*bern (4/5) (x 3) := by
  rcases Bool.eq_false_or_eq_true (x 0) with h|h <;> rcases Bool.eq_false_or_eq_true (x 1) with u|u <;>
    rcases Bool.eq_false_or_eq_true (x 2) with v|v <;> rcases Bool.eq_false_or_eq_true (x 3) with c|c <;>
    norm_num [μ,law,within,cat,massNum,factor,Tagged.base,bern,bias,den,big,h,c,u,v]
#print axioms independent_bits
theorem mu_pos (x) : 0<μ x := mul_pos (Tagged.base_pos _) (inner_pos _)
theorem nu_pos (r x) : 0<ν r x := mul_pos (Tagged.alt_pos _ _) (inner_pos _)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1500000 in
theorem counts : ∀j : Fin 3×Bool,(∑ x∈univ.filter (fun x => key x=j),massNum x)=5*parityNum j.2 := by decide
theorem grouped (v : Fin 3→ℝ) (f : Fin 3→Bool→ℝ) :
    (∑x,law v x*f (cat x) (odd x))=∑i,v i*(ε*f i false+(1-ε)*f i true) := by
  classical
  rw [←sum_fiberwise univ key (fun x => law v x*f (cat x) (odd x))]
  have local_eq (j : Fin 3×Bool) : ∑x∈univ.filter (fun x => key x=j),law v x*f (cat x) (odd x)=
        v j.1*parityMass j.2*f j.1 j.2 := by
    calc
      _ = ∑x∈univ.filter (fun x => key x=j),within x*(v j.1*f j.1 j.2) := by
        apply sum_congr rfl;intro x hx
        have h := (mem_filter.mp hx).2
        have ca : cat x=j.1 := congrArg Prod.fst h
        have od : odd x=j.2 := congrArg Prod.snd h
        simp only [law,ca,od];ring
      _ = _ := by
        rw [←sum_mul]
        have cv : (∑x∈univ.filter (fun x => key x=j),within x)=parityMass j.2 := by
          unfold within parityMass;rw [←sum_div,←Nat.cast_sum,counts];push_cast;ring
        rw [cv];ring
  simp_rw [local_eq];rw [Fintype.sum_prod_type];apply sum_congr rfl;intro i _
  have t : parityMass true=1-ε := by norm_num [parityMass,parityNum,ε,den,big,evenNum]
  simp [t,show parityMass false=ε from rfl];ring
theorem category (v f : Fin 3→ℝ) : ∑x,law v x*f (cat x)=∑i,v i*f i := by
  rw [grouped v (fun i _ => f i)];apply sum_congr rfl;intro i _;ring
theorem total (v : Fin 3→ℝ) (norm : ∑i,v i=1) : ∑x,law v x=1 := by simpa [norm] using category v (fun _ => 1)
theorem mu_total : ∑x,μ x=1 := total _ (by norm_num [Fin.sum_univ_succ,Tagged.base])
theorem nu_total (r) : ∑x,ν r x=1 := total _ (by cases r <;> norm_num [Fin.sum_univ_succ,Tagged.altered,Tagged.nums])
theorem even_expect (v : Fin 3→ℝ) (norm : ∑i,v i=1) : ∑x,law v x*(even x:ℝ)=ε := by
  have h := grouped v (fun _ b => ((!b).toNat:ℝ))
  simpa only [even,Bool.not_false,Bool.not_true,Bool.toNat_true,Bool.toNat_false,Nat.cast_one,Nat.cast_zero,
    mul_one,mul_zero,add_zero,←sum_mul,norm,one_mul] using h
theorem fee_mean (r : Bool) : ∑x,ν r x*((fee r x:ℝ)-even x)=86/64-ε := by
  simp_rw [mul_sub,sum_sub_distrib]
  unfold ν
  rw [show (∑x,law (Tagged.altered r) x*(fee r x:ℝ))=_ from category (Tagged.altered r) (fun i => (Tagged.fees r i:ℝ)),
    even_expect (Tagged.altered r) (by cases r <;> norm_num [Fin.sum_univ_succ,Tagged.altered,Tagged.nums])]
  cases r <;> norm_num [Fin.sum_univ_succ,Tagged.altered,Tagged.nums,Tagged.fees]
theorem entropy (r : Bool) : (∑x,ν r x*Real.log (ν r x/μ x))<Real.log (40/23) := by
  let a := Tagged.nums r
  let z i := Tagged.altered r i/Tagged.base i
  have zp i : 0<z i := div_pos (Tagged.alt_pos _ _) (Tagged.base_pos _)
  have rel (x) : ν r x/μ x=z (cat x) := by unfold ν μ law z;field_simp [(inner_pos _).ne',(Tagged.base_pos _).ne']
  have bound : (∏ i,z i^(a i))<(40/23:ℝ)^64 := by
    cases r <;> norm_num [Fin.prod_univ_succ,z,a,Tagged.altered,Tagged.nums,Tagged.base]
  have lt := Real.log_lt_log (prod_pos (fun i _ => pow_pos (zp i) _)) bound
  rw [Real.log_prod (fun i _ => (pow_pos (zp i) (a i)).ne'),Real.log_pow] at lt
  simp_rw [Real.log_pow] at lt
  simp_rw [rel];rw [show (∑x,ν r x*Real.log (z (cat x)))=_ from category _ (fun i => Real.log (z i))]
  have e : (∑ i,Tagged.altered r i*Real.log (z i))*64 = ∑ i,(a i:ℝ)*Real.log (z i) := by
    rw [sum_mul];apply sum_congr rfl;intro i _;dsimp [Tagged.altered,a];ring
  norm_num at lt;linarith
end
end QueryDiscount.BooleanGadget
