import QueryMarginalSource
import QueryPairWords
namespace QueryDiscount.MarginalKernel
open Finset PairCertificate
open scoped BigOperators
noncomputable section

def flat : Cert.Law (Fin 4) := ⟨fun _ => 1/4,fun _ => by norm_num,by norm_num⟩
def rawModel (n : ℕ) := copies (lawModel flat) (Fin n)
theorem correct_loss {n} (T : Tree (Fin n×Fin 4) (Fin n→Fin 3)) (x : Fin n→Fin 4) :
    successAt (rawModel n) x T=1-wordLoss T x := by
  let z:=T.output letterTest x
  have good : (rawModel n).valid x (T.output (rawModel n).test x)=true ↔ z=fun i => result (x i) := by
    change (rawModel n).valid x z=true ↔ _
    simp only [rawModel,copies,lawModel,decide_eq_true_eq]
    exact ⟨fun h => funext (fun i => (h i).symm),fun h i => (congrFun h i).symm⟩
  by_cases h : z=fun i => result (x i)
  · rw [successAt,if_pos (good.mpr h)]
    change _=1-(if z=fun i => result (x i) then 0 else 1);rw [if_pos h];norm_num
  · rw [successAt,if_neg (fun a => h (good.mp a))]
    change _=1-(if z=fun i => result (x i) then 0 else 1);rw [if_neg h];norm_num

theorem err_floor : ∃N:ℕ,∀n≥N,(319/80000:ℝ)*Real.exp (-(9761/200000:ℝ)*n)≤
    Cert.err (rawModel n) ⌊(9931/5000:ℝ)*n⌋₊ := by
  obtain ⟨N,H⟩ := worst_words
  refine ⟨N,?_⟩
  intro n hn
  let b:=⌊(9931/5000:ℝ)*n⌋₊
  let a := (319/80000:ℝ)*Real.exp (-(9761/200000:ℝ)*n)
  have sup : sSup (guaranteedBudget (rawModel n) b)≤1-a := by
    apply csSup_le ⟨_,budget_nonempty _ _⟩;rintro u ⟨A,cap,g⟩
    obtain ⟨x,hx⟩ := H n hn A cap
    have mix : A.mean (successAt (rawModel n) x)=1-A.mean (fun T => wordLoss T x) := by
      unfold Lottery.mean;simp_rw [correct_loss,mul_sub,mul_one,sum_sub_distrib,A.normalized]
    have known := g x;rw [mix] at known;dsimp [a];linarith
  change a≤1-sSup _;linarith

/-- At every large length there is an exactly linear-order independent
known source which beats all separately known iid laws in failure base. -/
theorem linear_independence_gap :
    ∃N:ℕ,∀n≥N,∃P : Cert.Law (Fin n→Fin 4),
      (∀S : Finset (Fin n),S.card≤n/1000000 → ∀w,
        (∑x,P.p x*cylinder S w x)=(1/4:ℝ)^S.card) ∧
      ∀T : Tree (Fin n×Fin 4) (Fin n→Fin 3),
        (∀x,T.depth letterTest x≤⌊(9931/5000:ℝ)*n⌋₊) →
        (319/80000:ℝ)*Real.exp (-(48833/1000000:ℝ)*n)≤∑x,P.p x*wordLoss T x := by
  classical
  obtain ⟨N,H⟩ := err_floor
  refine ⟨N,?_⟩;intro n hn
  let k := n/1000000
  let b := ⌊(9931/5000:ℝ)*n⌋₊
  obtain ⟨q,qp,qn,hard⟩ := Cert.finite_hard (rawModel n) b
  let P := repair q flat.p k 4
  have R := repair_law flat.p flat.norm (by intro i;norm_num [flat]) q qn qp k
    (by norm_num : (1:ℝ)≤4) (by intro i;norm_num [flat])
  let law : Cert.Law (Fin n→Fin 4) := ⟨P,R.2.1,R.2.2.2⟩
  refine ⟨law,?_,?_⟩
  · intro S sk w
    change (∑x,repair q flat.p k 4 x*cylinder S w x)=_
    rw [R.2.2.1 S sk w];simp [marginal,flat]
  · intro T cap
    let B:=budget (Fin n) k 4
    have bp : 0<B := budget_pos (by norm_num) _
    have ck : (k:ℝ)≤n/1000000 := by
      apply (le_div_iff₀ (by norm_num : (0:ℝ)<1000000)).mpr
      exact_mod_cast Nat.div_mul_le_self n 1000000
    have bound := linear_price n k (by norm_num : 0≤(4:ℝ)) (by norm_num) ck
    have dom (x) : q x≤B*P x := ((div_le_iff₀ bp).mp (R.1 x)).trans_eq (mul_comm ..)
    have err := (H n hn).trans (hard T cap)
    simp_rw [correct_loss,sub_sub_cancel] at err
    have lossnn (x) : 0≤wordLoss T x := by unfold wordLoss;split <;> norm_num
    have sum := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_right (dom x) (lossnn x))
    simp_rw [mul_assoc] at sum;rw [←mul_sum] at sum
    have price : B≤Real.exp (28/1000000*n) := (Real.exp_log bp) ▸ Real.exp_le_exp.mpr bound
    have non : 0≤∑x,P x*wordLoss T x := sum_nonneg (fun x _ => mul_nonneg (R.2.1 x) (lossnn x))
    have fin := (err.trans sum).trans (mul_le_mul_of_nonneg_right price non)
    have eq : Real.exp (28/1000000*n) * ((319/80000:ℝ)*Real.exp (-(48833/1000000:ℝ)*n)) =
        (319/80000:ℝ)*Real.exp (-(9761/200000:ℝ)*n) := by
      rw [mul_left_comm,←Real.exp_add];congr 2;ring
    exact (le_of_mul_le_mul_left (eq.le.trans fin) (Real.exp_pos _))
#print axioms linear_independence_gap
end
end QueryDiscount.MarginalKernel
