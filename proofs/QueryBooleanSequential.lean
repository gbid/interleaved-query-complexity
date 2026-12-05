import QueryBooleanLaw
namespace QueryDiscount.BooleanGadget
open Finset Adaptive
open scoped BigOperators
abbrev Policy := Tree Q Bool
def wrong (T : Policy) (x : Input) := decide (T.output test x≠answer x)
def unsound (T : Policy) := decide (∃x,T.output test x≠answer x)
def paid (r : Bool) (x : Input) : ℝ := (fee r x:ℝ)-even x
theorem global_certificate {n : ℕ} (P : Plan Input Policy n) (w : Word Input n)
    (all : hit (fun T _ => unsound T) P w=false) :
    (n:ℝ)+payoff paid (P.map chooseRisk) w ≤ payoff (fun T x => (T.depth test x:ℝ)) P w := by
  induction P with
  | stop => simp [payoff,Plan.map]
  | @step n T k ih =>
    simp only [hit,Bool.or_eq_false_iff] at all
    have eq : ∀x,T.output test x=answer x := by simpa [unsound] using all.1
    have le := (Nat.cast_le (α:=ℝ)).mpr (classify T eq w.1)
    have rest := ih w.1 w.2 all.2
    simp only [payoff,Plan.map,Nat.cast_succ];unfold paid at rest ⊢;push_cast at le;linarith
theorem sequential_physical :
    ∃ η ρ σ : ℝ,0<η ∧ 0≤ρ ∧ ρ<1 ∧ 0≤σ ∧ σ<1 ∧
      ∀ n (P : Plan Input Policy n),
        (∀ w,payoff (fun T x => (T.depth test x:ℝ)) P w≤(7/3:ℝ)*n) →
        η*(1-ρ^n-σ^n)*(23/40:ℝ)^n≤failure μ wrong P := by
  classical
  have drift (r : Bool) : (4/3:ℝ)<∑x,ν r x*paid r x := by
    change 4/3<∑x,ν r x*((fee r x:ℝ)-even x);rw [fee_mean];linarith [smallε]
  obtain ⟨ρ,σ,rp,rs,sp,ss,h⟩ := sequential_converse μ ν paid mu_pos nu_pos nu_total (4/3) (Real.log (40/23)) drift entropy
  let η := univ.inf' (univ_nonempty : (univ : Finset Input).Nonempty) μ
  have min_le (x : Input) : η≤μ x := inf'_le _ (mem_univ x)
  obtain ⟨y,_,ey⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset Input).Nonempty) μ
  have ep : 0<η := by change 0<univ.inf' _ μ;rw [ey];exact mu_pos y
  have es : η≤1 := (min_le y).trans (mu_total ▸ single_le_sum (fun x _ => (mu_pos x).le) (mem_univ y))
  refine ⟨η,ρ,σ,ep,rp,rs,sp,ss,?_⟩;intro n P bd
  have miss (T : Policy) (u : unsound T=true) : η≤∑x,if wrong T x then μ x else 0 := by
    obtain ⟨x,hx⟩ : ∃x,T.output test x≠answer x := by simpa [unsound] using u
    have row : (if wrong T x then μ x else 0)=μ x := by simp [wrong,hx]
    have le := single_le_sum (s:=(univ:Finset Input)) (f:=fun v => if wrong T v then μ v else 0)
      (fun v _ => by split <;> first | exact (mu_pos _).le | exact le_rfl) (mem_univ x)
    exact (min_le x).trans (row ▸ le)
  have f := first_unsound μ (fun x => (mu_pos x).le) mu_total wrong unsound ep.le es miss P
  have dom : (1-ρ^n-σ^n)*Real.exp (-Real.log (40/23)*n) ≤ failure μ (fun T _ => unsound T) P := by
    apply (h n (P.map chooseRisk)).trans;rw [failure_mass μ mu_total];apply sum_le_sum;intro w _
    rw [weight_map];split
    · rename_i high
      have fail : hit (fun T _ => unsound T) P w=true := by
        by_contra! no
        have g := global_certificate P w (Bool.eq_false_iff.mpr no)
        linarith [bd w]
      simp [fail]
    · split <;> first | exact (mass_pos (fun _ : Policy => μ) (fun _ => mu_pos) P w).le | exact le_rfl
  have expval : Real.exp (-Real.log (40/23)*n)=(23/40:ℝ)^n := by
    rw [mul_comm,Real.exp_nat_mul,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ)<40/23)];norm_num
  rw [expval] at dom
  rw [mul_assoc];exact (mul_le_mul_of_nonneg_left dom ep.le).trans f
#print axioms sequential_physical
end QueryDiscount.BooleanGadget
