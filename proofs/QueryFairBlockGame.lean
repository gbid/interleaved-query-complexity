import QueryRiskMomentGap
import QueryBlockPhysical
import QueryBlockGame

namespace QueryDiscount.FairBlockGame
open Finset Adaptive Fair RiskMoment
open scoped BigOperators
noncomputable section

abbrev Raw (k : ℕ) := Fin k → Fair.X
def Action (k : ℕ) := {T : Tree (Fin k × Fair.Q) (Fin k → Bool) //
    Exact (copies Fair.model (Fin k)) univ T ∧ ∀ x,T.depth (copies Fair.model (Fin k)).test x≤5*k}
def cost {k} (a : Action k) (x : Raw k) : ℝ := a.val.depth (copies Fair.model (Fin k)).test x
def nom {k} (_ : Action k) (x : Raw k) : ℝ := (copies Fair.model (Fin k)).mass x

theorem payoff_div {X A : Type} (f : A → X → ℝ) (c : ℝ) {m : ℕ} (T : Plan X A m) (w : Word X m) :
    Adaptive.payoff (fun a x => f a x / c) T w=Adaptive.payoff f T w / c := by
  induction T with
  | stop => simp [Adaptive.payoff]
  | step a k ih => simp only [Adaptive.payoff,ih,add_div]

theorem finite :
    ∃ρ : ℝ,0≤ρ ∧ ρ<1 ∧ ∀ k m : ℕ, 0<k → 0<m → ∀T : Plan (Raw k) (Action k) m,
      let E := univ.filter (fun w => (389/100:ℝ)*k*m<Adaptive.payoff cost T w)
      0 < (∑w∈E,Adaptive.weight nom T w) ∧
        (1-ρ^m)*(-Real.log (∑w∈E,Adaptive.weight nom T w)) ≤ Real.log (100/57)*k*m+Real.log 2 := by
  classical
  let t : ℝ := (389/100)/5
  let u : ℝ := (779/200)/5
  obtain ⟨ρ,rp,rs,all⟩ := BlockGame.finite (t:=t) (u:=u) (by norm_num [u]) (by norm_num [u]) (by norm_num [t,u])
  refine ⟨ρ,rp,rs,?_⟩
  intro k m kp mp T E
  let M := copies Fair.model (Fin k)
  let B : Tree Fair.Q Bool := probe.substitute id (rest false)
  have ex : Exact Fair.model univ B := by
    intro x _
    have out := substitute_output probe id (rest false) test test x x (fun _ => rfl)
    rw [(probe_ok x).1,(rest_ok false x).1] at out
    change decide (ans x=B.output test x)=true
    exact decide_eq_true out.symm
  have prices (s : ℝ) (hs : 0≤s) (A : Tree Fair.Q Bool) (hA : Exact Fair.model univ A) :
      Real.exp (s*(39/10)-Real.log (100/57))≤score Fair.model (Real.exp s) univ A := by
    rw [Real.exp_sub,Real.exp_log (by norm_num)]
    convert margin_price s hs A hA using 1 <;> ring
  have response (a : Action k) := BlockPhysical.response Fair.model mu_pos mu_total ⟨B,ex⟩
    (by norm_num : (779/200:ℝ)<39/10) prices kp a.val a.property.1
  choose q qp qn work ent using response
  have norm (a : Action k) : ∑x,nom a x=1 := by
    change (∑x:Fin k→Fair.X,∏i,μ (x i))=1
    rw [←Fintype.prod_sum (fun _ : Fin k => μ)];simp [mu_total]
  have pos (a : Action k) (x : Raw k) : 0<nom a x := by
    change 0<∏i,μ (x i);exact prod_pos (fun i _ => mu_pos (x i))
  have scale : 0<(5:ℝ)*k := by positivity
  let d (a : Action k) x := cost a x/(5*k)
  have small (a : Action k) (x : Raw k) : 0≤d a x ∧ d a x≤1 := by
    refine ⟨div_nonneg (Nat.cast_nonneg _) scale.le,(div_le_one scale).mpr ?_⟩
    unfold cost
    exact_mod_cast a.property.2 x
  have mean (a : Action k) : u≤∑x,q a x*d a x := by
    have e : (∑x,q a x*d a x) = (∑x,q a x*cost a x)/(5*k) := by
      simp only [d,←mul_div_assoc,sum_div]
    rw [e,le_div_iff₀ scale]
    change (779/200/5)*(5*(k:ℝ))≤_
    convert work a using 1 <;> first | rfl | ring
  have res := all nom q d pos qp norm qn small mean (Real.log (100/57)*k) ent m mp T
  have sets : univ.filter (fun w => t*m<Adaptive.payoff d T w)=E := by
    ext w;simp only [E,mem_filter,mem_univ,true_and]
    rw [show Adaptive.payoff d T w=Adaptive.payoff cost T w/(5*k) from payoff_div ..,lt_div_iff₀ scale]
    dsimp [t];ring_nf
  simpa only [sets] using res

#print axioms finite
end
end QueryDiscount.FairBlockGame
