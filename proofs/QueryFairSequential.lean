import QueryFairLaw
namespace QueryDiscount.Fair
noncomputable section
open Finset Adaptive
open scoped BigOperators
abbrev Policy := Tree Q Bool
def wrong (T : Policy) (x : X) := decide (T.output test x≠ans x)
def unsound (T : Policy) := decide (∃x,T.output test x≠ans x)
def choice (T : Policy) : Action := if h : ∀x,T.output test x=ans x then
  (Classical.choose (physical_quantile T h),Classical.choose (Classical.choose_spec (physical_quantile T h)))
  else (false,Equiv.refl X)
theorem local_cert (T : Policy) (ex : ∀x,T.output test x=ans x) (x : X) :
    fee (choice T) x≤T.depth test x := by
  unfold choice fee;rw [dif_pos ex];exact_mod_cast Classical.choose_spec (Classical.choose_spec (physical_quantile T ex)) x
theorem global_certificate {n : ℕ} (P : Plan X Policy n) (w : Word X n)
    (all : hit (fun T _ => unsound T) P w=false) :
    Adaptive.payoff fee (P.map choice) w ≤ Adaptive.payoff (fun T x => (T.depth test x:ℝ)) P w := by
  induction P with
  | stop => rfl
  | @step n T k ih =>
    simp only [hit,Bool.or_eq_false_iff] at all
    have eq : ∀x,T.output test x=ans x := by simpa [unsound] using all.1
    exact add_le_add (local_cert T eq w.1) (ih w.1 w.2 all.2)
theorem sequential_physical :
    ∃ρ σ : ℝ,0≤ρ ∧ ρ<1 ∧ 0≤σ ∧ σ<1 ∧ ∀ n (P : Plan X Policy n),
      (∀w,Adaptive.payoff (fun T x => (T.depth test x:ℝ)) P w≤(35/9:ℝ)*n) →
      (1/32:ℝ)*(1-ρ^n-σ^n)*(57/100:ℝ)^n≤failure μ wrong P := by
  classical
  obtain ⟨ρ,σ,rp,rs,sp,ss,h⟩ := sequential_converse μ ν fee mu_pos nu_pos nu_total (35/9) (Real.log (100/57)) drift entropy
  refine ⟨ρ,σ,rp,rs,sp,ss,?_⟩;intro n P bd
  have miss (T : Policy) (u : unsound T=true) : (1/32:ℝ)≤∑x,if wrong T x then μ x else 0 := by
    obtain ⟨x,hx⟩ : ∃x,T.output test x≠ans x := by simpa [unsound] using u
    have row : (if wrong T x then μ x else 0)=1/32 := by simp [wrong,hx,μ]
    have le := single_le_sum (s:=(univ:Finset X)) (f:=fun v => if wrong T v then μ v else 0)
      (fun v _ => by split <;> first | exact (mu_pos _).le | exact le_rfl) (mem_univ x)
    exact row ▸ le
  have f := first_unsound μ (fun x => (mu_pos x).le) mu_total wrong unsound (by norm_num : (0:ℝ)≤1/32) (by norm_num) miss P
  have dom : (1-ρ^n-σ^n)*Real.exp (-Real.log (100/57)*n)≤failure μ (fun T _ => unsound T) P := by
    apply (h n (P.map choice)).trans;rw [failure_mass μ mu_total];apply sum_le_sum;intro w _
    rw [weight_map];split
    · rename_i high
      have fail : hit (fun T _ => unsound T) P w=true := by
        by_contra! no
        have g := global_certificate P w (Bool.eq_false_iff.mpr no)
        linarith [bd w]
      simp [fail]
    · split <;> first | exact (mass_pos (fun _ : Policy => μ) (fun _ => mu_pos) P w).le | exact le_rfl
  have expval : Real.exp (-Real.log (100/57)*n)=(57/100:ℝ)^n := by
    rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<100/57)];norm_num
  rw [expval] at dom;rw [mul_assoc];exact (mul_le_mul_of_nonneg_left dom (by norm_num)).trans f
#print axioms sequential_physical
end
end QueryDiscount.Fair
