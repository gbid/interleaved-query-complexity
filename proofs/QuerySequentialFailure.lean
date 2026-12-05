import QueryTaggedLaw
namespace QueryDiscount.Adaptive
open Finset
open scoped BigOperators
variable {X A B : Type} [Fintype X]

def Plan.map (g : A→B) : {n : ℕ} → Plan X A n → Plan X B n
  | _,.stop => .stop
  | _,.step a k => .step (g a) (fun x => (k x).map g)

theorem weight_map (m : X→ℝ) (g : A→B) {n : ℕ} (P : Plan X A n) (w : Word X n) :
    weight (fun _ => m) (P.map g) w=weight (fun _ => m) P w := by
  induction P with
  | stop => rfl
  | step a k ih => simp only [Plan.map,weight,ih]

def hit (bad : A→X→Bool) : {n : ℕ}→Plan X A n→Word X n→Bool
  | _,.stop,_ => false
  | _,.step a k,w => bad a w.1 || hit bad (k w.1) w.2

noncomputable def failure (μ : X→ℝ) (bad : A→X→Bool) : {n : ℕ}→Plan X A n→ℝ
  | _,.stop => 0
  | _,.step a k => ∑x,μ x*(if bad a x then 1 else failure μ bad (k x))

theorem failure_mass (μ : X→ℝ) (norm : ∑x,μ x=1) (bad : A→X→Bool)
    {n : ℕ} (P : Plan X A n) :
    failure μ bad P=∑w,if hit bad P w then weight (fun _ => μ) P w else 0 := by
  induction P with
  | stop => simp [failure,hit]
  | step a k ih =>
    change _ = ∑ w : X×_,if bad a w.1 || hit bad (k w.1) w.2 then μ w.1*weight (fun _ => μ) (k w.1) w.2 else 0
    rw [Fintype.sum_prod_type];apply sum_congr rfl;intro x _
    by_cases v : bad a x=true
    · simp [v,←mul_sum,mass_total (fun _ : A => μ) (fun _ => norm)]
    · simp [v,ih,mul_sum,mul_ite]

theorem failure_bounds (m : X→ℝ) (mp : ∀x,0≤m x) (norm : ∑x,m x=1) (bad : A→X→Bool)
    {n : ℕ} (P : Plan X A n) : 0≤failure m bad P ∧ failure m bad P≤1 := by
  induction P with
  | stop => exact ⟨le_rfl,zero_le_one⟩
  | step a k ih =>
    constructor
    · apply sum_nonneg;intro x _;apply mul_nonneg (mp x);split <;> first | exact zero_le_one | exact (ih x).1
    · rw [←norm];apply sum_le_sum;intro x _;apply mul_le_of_le_one_right (mp x)
      split <;> first | exact le_rfl | exact (ih x).2

theorem first_unsound (m : X→ℝ) (mp : ∀x,0≤m x) (norm : ∑x,m x=1) (bad : A→X→Bool)
    (unsound : A→Bool) {η : ℝ} (pos : 0≤η) (small : η≤1)
    (miss : ∀a,unsound a=true → η≤∑x,if bad a x then m x else 0) {n : ℕ} (P : Plan X A n) :
    η*failure m (fun a _ => unsound a) P≤failure m bad P := by
  induction P with
  | stop => simp [failure]
  | step a k ih =>
    by_cases e : unsound a=true
    · simp only [failure,e,ite_true,mul_one,norm]
      apply (miss a e).trans;apply sum_le_sum;intro x _
      split <;> first | simp | exact mul_nonneg (mp _) (failure_bounds m mp norm bad _).1
    · simp only [failure,e,Bool.false_eq_true,ite_false,mul_sum]
      apply sum_le_sum;intro x _;rw [mul_left_comm];apply mul_le_mul_of_nonneg_left _ (mp x)
      split
      · exact (ih x).trans (failure_bounds m mp norm bad _).2
      · exact ih x
end QueryDiscount.Adaptive

namespace QueryDiscount.Tagged
open Finset Adaptive
open scoped BigOperators
abbrev Policy := Tree Q Out
def wrong (T : Policy) (x : Input) := decide (T.output test x≠answer x)
def unsound (T : Policy) := decide (∃x,T.output test x≠answer x)
def chooseRisk (T : Policy) := decide (headHard T=some 3)

theorem global_certificate {n : ℕ} (P : Plan Input Policy n) (w : Word Input n)
    (all : hit (fun T _ => unsound T) P w=false) :
    (n:ℝ)+payoff (fun r x => (cost r x:ℝ)) (P.map chooseRisk) w ≤ payoff (fun T x => (T.depth test x:ℝ)) P w := by
  induction P with
  | stop => simp [payoff,Plan.map]
  | @step n T k ih =>
    simp only [hit,Bool.or_eq_false_iff] at all
    have eq : ∀x,T.output test x=answer x := by simpa [unsound] using all.1
    have le := (Nat.cast_le (α:=ℝ)).mpr (classify T eq w.1)
    have rest := ih w.1 w.2 all.2
    simp only [payoff,Plan.map,Nat.cast_succ];dsimp [chooseRisk] at *;push_cast at le;linarith

theorem sequential_physical :
    ∃ K ρ σ : ℝ,K<Real.log (7/4) ∧ 0≤ρ ∧ ρ<1 ∧ 0≤σ ∧ σ<1 ∧
      ∀ n (P : Plan Input Policy n),
        (∀ w,payoff (fun T x => (T.depth test x:ℝ)) P w≤(7/3:ℝ)*n) →
        (1/84:ℝ)*(1-ρ^n-σ^n)*Real.exp (-K*n)≤failure μ wrong P := by
  obtain ⟨K,ρ,σ,sm,rp,rs,sp,ss,h⟩ := strict_sequential
  refine ⟨K,ρ,σ,sm,rp,rs,sp,ss,?_⟩;intro n P bd
  have miss (T : Policy) (u : unsound T=true) : (1/84:ℝ)≤∑x,if wrong T x then μ x else 0 := by
    obtain ⟨x,hx⟩ : ∃x,T.output test x≠answer x := by simpa [unsound] using u
    have row : (if wrong T x then μ x else 0)=μ x := by simp [wrong,hx]
    have le := single_le_sum (s:=(univ:Finset Input)) (f:=fun v => if wrong T v then μ v else 0)
      (fun v _ => by split <;> first | exact (mu_pos _).le | exact le_rfl) (mem_univ x)
    exact (min_atom x).trans (row ▸ le)
  have f := first_unsound μ (fun x => (mu_pos x).le) mu_total wrong unsound (by norm_num : (0:ℝ)≤1/84) (by norm_num) miss P
  have dom : (1-ρ^n-σ^n)*Real.exp (-K*n) ≤ failure μ (fun T _ => unsound T) P := by
    apply (h n (P.map chooseRisk)).trans;rw [failure_mass μ mu_total];apply sum_le_sum;intro w _
    rw [weight_map];split
    · rename_i high
      have fail : hit (fun T _ => unsound T) P w=true := by
        by_contra! no
        have g := global_certificate P w (Bool.eq_false_iff.mpr no)
        linarith [bd w]
      simp [fail]
    · split <;> first | exact (mass_pos (fun _ : Policy => μ) (fun _ => mu_pos) P w).le | exact le_rfl
  rw [mul_assoc];exact (mul_le_mul_of_nonneg_left dom (by norm_num)).trans f
#print axioms sequential_physical
end QueryDiscount.Tagged
