import QueryRandomUpper
namespace QueryDiscount.Adaptive
open Finset Filter
open scoped BigOperators Topology
variable {X A : Type}

def Word (X : Type) : ℕ → Type
  | 0 => Unit
  | n+1 => X × Word X n
instance [Fintype X] : (n : ℕ) → Fintype (Word X n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n+1 => @instFintypeProd X (Word X n) _ (instFintypeWord n)

inductive Plan (X A : Type) : ℕ→Type where
  | stop : Plan X A 0
  | step {n} (action : A) (next : X → Plan X A n) : Plan X A (n+1)

def weight (p : A → X → ℝ) : {n : ℕ} → Plan X A n → Word X n → ℝ
  | _,.stop,_ => 1
  | _,.step a next,w => p a w.1 * weight p (next w.1) w.2

def payoff (f : A → X → ℝ) : {n : ℕ} → Plan X A n → Word X n → ℝ
  | _,.stop,_ => 0
  | _,.step a next,w => f a w.1 + payoff f (next w.1) w.2

theorem mass_pos {n : ℕ} (p : A→X→ℝ) (pp : ∀a x,0<p a x) (P : Plan X A n) (w : Word X n) : 0<weight p P w := by
  induction P with
  | stop => exact zero_lt_one
  | step a k ih => exact mul_pos (pp _ _) (ih _ _)

variable [Fintype X]
theorem mass_total {n : ℕ} (p : A→X→ℝ) (norm : ∀a,∑ x,p a x=1) (P : Plan X A n) :
    ∑ w,weight p P w=1 := by
  induction P with
  | stop => change (∑ _ : Unit,(1:ℝ))=1;simp
  | step a k ih =>
    change (∑ w : X×_,p a w.1*weight p (k w.1) w.2)=1
    rw [Fintype.sum_prod_type];simp_rw [←mul_sum,ih,mul_one];exact norm _

theorem path_moment {n : ℕ} (p f : A→X→ℝ) (pp : ∀a x,0≤p a x) (s b ρ : ℝ)
    (bound : ∀a,∑ x,p a x*Real.exp (s*(f a x-b))≤ρ) (P : Plan X A n) :
    ∑ w,weight p P w*Real.exp (s*(payoff f P w-b*n))≤ρ^n := by
  induction P with
  | stop => change (∑ _ : Unit,(1:ℝ)*Real.exp (s*(0-b*((0:ℕ):ℝ))))≤ρ^0;simp
  | @step n a k ih =>
    change (∑ w : X×_,(p a w.1*weight p (k w.1) w.2)*Real.exp (s*((f a w.1+payoff f (k w.1) w.2)-b*(n+1:ℕ)))) ≤ _
    rw [Fintype.sum_prod_type,pow_succ]
    calc
      _ = ∑ x,(p a x*Real.exp (s*(f a x-b)))*(∑ v,weight p (k x) v*Real.exp (s*(payoff f (k x) v-b*n))) := by
        apply sum_congr rfl;intro x _;rw [mul_sum];apply sum_congr rfl;intro v _
        push_cast
        rw [show s*(f a x+payoff f (k x) v-b*(n+1))=s*(f a x-b)+s*(payoff f (k x) v-b*n) by ring,Real.exp_add];ring
      _ ≤ ∑ x,(p a x*Real.exp (s*(f a x-b)))*ρ^n := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ih x) (mul_nonneg (pp _ _) (Real.exp_nonneg _)))
      _ ≤ _ := by
        rw [←sum_mul,mul_comm (ρ^n)]
        have non : 0≤ρ := (sum_nonneg (fun x _ => mul_nonneg (pp a x) (Real.exp_nonneg _))).trans (bound a)
        exact mul_le_mul_of_nonneg_right (bound a) (pow_nonneg non _)

theorem adaptive_tail [Fintype A] [Nonempty A] (p f : A→X→ℝ) (pp : ∀a x,0<p a x)
    (norm : ∀a,∑ x,p a x=1) (b : ℝ) (strict : ∀a,∑ x,p a x*f a x<b) :
    ∃ ρ : ℝ,0≤ρ ∧ ρ<1 ∧ ∀ n (P : Plan X A n),
      (∑ w,if b*n ≤ payoff f P w then weight p P w else 0)≤ρ^n := by
  classical
  let v (s : ℝ) (a : A) := ∑ x,p a x*Real.exp (s*(f a x-b))
  have small : ∀ᶠ s in 𝓝[>] (0:ℝ),∀ a∈(univ:Finset A),v s a<1 :=
    (eventually_all_finset _).mpr (fun a _ => moment_small univ (p a) (f a) (norm a) (strict a))
  obtain ⟨s,hs,sp⟩ := (small.and (show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin)).exists
  obtain ⟨a,ha,e⟩ := (univ:Finset A).exists_mem_eq_sup' univ_nonempty (v s)
  refine ⟨_,?_,e.trans_lt (hs a ha),?_⟩
  · rw [e];exact sum_nonneg (fun x _ => mul_nonneg (pp a x).le (Real.exp_nonneg _))
  intro n P;apply le_trans _ (path_moment p f (fun a x => (pp a x).le) s b _ (fun j => le_sup' (v s) (mem_univ j)) P)
  apply sum_le_sum;intro w _;split
  · rename_i h;exact le_mul_of_one_le_right (mass_pos p pp P w).le (Real.one_le_exp (mul_nonneg sp.le (sub_nonneg.mpr h)))
  · exact mul_nonneg (mass_pos p pp P w).le (Real.exp_nonneg _)

theorem change_path (μ : X→ℝ) (ν : A→X→ℝ) (mp : ∀x,0<μ x) (vp : ∀a x,0<ν a x)
    {n : ℕ} (P : Plan X A n) (w : Word X n) :
    weight ν P w=weight (fun _ => μ) P w*Real.exp (payoff (fun a x => Real.log (ν a x/μ x)) P w) := by
  induction P with
  | stop => simp [weight,payoff]
  | step a k ih =>
    simp only [weight,payoff,Real.exp_add,Real.exp_log (div_pos (vp _ _) (mp _))]
    rw [ih w.1 w.2];field_simp [(mp w.1).ne']

theorem negative_path (f : A→X→ℝ) {n : ℕ} (P : Plan X A n) (w : Word X n) :
    payoff (fun a x => -f a x) P w = -payoff f P w := by
  induction P with
  | stop => simp [payoff]
  | step a k ih => simp only [payoff,ih,neg_add]

theorem sequential_converse [Fintype A] [Nonempty A] (μ : X→ℝ) (ν f : A→X→ℝ)
    (mp : ∀x,0<μ x) (vp : ∀a x,0<ν a x) (vn : ∀a,∑ x,ν a x=1)
    (b K : ℝ) (cost : ∀a,b<∑ x,ν a x*f a x)
    (ent : ∀a,(∑ x,ν a x*Real.log (ν a x/μ x))<K) :
    ∃ ρ σ : ℝ,0≤ρ ∧ ρ<1 ∧ 0≤σ ∧ σ<1 ∧ ∀ n (P : Plan X A n),
      (1-ρ^n-σ^n)*Real.exp (-K*n) ≤
        ∑ w,if b*n<payoff f P w then weight (fun _ => μ) P w else 0 := by
  classical
  obtain ⟨ρ,rp,rs,lo⟩ := adaptive_tail ν (fun a x => -f a x) vp vn (-b) (fun a => by simpa [sum_neg_distrib] using neg_lt_neg (cost a))
  let l a x := Real.log (ν a x/μ x)
  obtain ⟨σ,sp,ss,hi⟩ := adaptive_tail ν l vp vn K ent
  refine ⟨ρ,σ,rp,rs,sp,ss,?_⟩;intro n P
  let good w := if b*n<payoff f P w then weight (fun _ => μ) P w else 0
  have one (w) : weight ν P w ≤ (if -b*n≤payoff (fun a x => -f a x) P w then weight ν P w else 0)+
      (if K*n≤payoff l P w then weight ν P w else 0)+Real.exp (K*n)*good w := by
    have vn' := (mass_pos ν vp P w).le
    have mn := (mass_pos (fun _ : A => μ) (fun _ x => mp x) P w).le
    have gp : 0≤good w := by unfold good;split <;> first | exact mn | exact le_rfl
    have ep := mul_nonneg (Real.exp_nonneg (K*n)) gp
    rw [negative_path]
    by_cases small : b*n<payoff f P w
    · simp only [neg_mul,neg_le_neg_iff,not_le.mpr small,ite_false,zero_add];split
      · linarith
      · rename_i light
        rw [change_path μ ν mp vp,show good w=weight (fun _ => μ) P w from if_pos small,mul_comm (Real.exp _)]
        simpa only [zero_add,l] using mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_not_ge light)) mn
    · simp only [neg_mul,neg_le_neg_iff,le_of_not_gt small,ite_true];split <;> linarith
  have agg := sum_le_sum (s:=univ) (fun w _ => one w)
  rw [mass_total ν vn P,sum_add_distrib,sum_add_distrib,←mul_sum] at agg
  have lb : 1-ρ^n-σ^n ≤ Real.exp (K*n)*∑ w,good w := by linarith [lo n P,hi n P]
  have e : Real.exp (K*n)*Real.exp (-K*n)=1 := by rw [←Real.exp_add];convert Real.exp_zero using 2;ring
  calc
    _ ≤ (Real.exp (K*n)*∑ w,good w)*Real.exp (-K*n) := mul_le_mul_of_nonneg_right lb (Real.exp_nonneg _)
    _ = _ := by rw [mul_right_comm,e,one_mul]
#print axioms sequential_converse
end QueryDiscount.Adaptive
