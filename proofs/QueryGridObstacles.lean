import QueryGridLines

namespace QueryDiscount.GridObstacles
open Finset Filter Cert GridSupport GridGeometry GridRecursion GridCompact GridLines
open scoped Topology
variable {X Q Z : Type} [Fintype Q] [Fintype Z] (M : Model X Q Z)
noncomputable def moment (U : Finset X) (a : Action M U) (v : Bool→ℝ) :=
  Real.log ((localMass M (child M U a.val true)*Real.exp (v true)+
    localMass M (child M U a.val false)*Real.exp (v false))/localMass M U)

theorem log_pos_arg (pos : ∀x,0<M.mass x) {U : Finset X} (a : Action M U) (v : Bool→ℝ) :
    0 < (localMass M (child M U a.val true)*Real.exp (v true)+
        localMass M (child M U a.val false)*Real.exp (v false))/localMass M U := by
  have P := positive_mass M pos a
  have T : 0≤localMass M (child M U a.val true) := sum_nonneg (fun x _ => M.nonneg x)
  have F : 0≤localMass M (child M U a.val false) := sum_nonneg (fun x _ => M.nonneg x)
  apply div_pos _ P
  by_cases ht : 0<localMass M (child M U a.val true)
  · exact add_pos_of_pos_of_nonneg (mul_pos ht (Real.exp_pos _)) (mul_nonneg F (Real.exp_pos _).le)
  · have hf : 0<localMass M (child M U a.val false) := by linarith [mass_partition M U a.val]
    exact add_pos_of_nonneg_of_pos (mul_nonneg T (Real.exp_pos _).le) (mul_pos hf (Real.exp_pos _))

theorem shift (pos : ∀x,0<M.mass x) {U : Finset X} (a : Action M U) (v : Bool→ℝ) (e : ℝ) :
    moment M U a (fun b => v b+e)=moment M U a v+e := by
  unfold moment
  simp only [Real.exp_add]
  rw [←mul_assoc,←mul_assoc,←add_mul,mul_div_right_comm,Real.log_mul (log_pos_arg M pos a v).ne' (Real.exp_ne_zero e),Real.log_exp]

theorem mono (pos : ∀x,0<M.mass x) {U : Finset X} (a : Action M U) {v w : Bool→ℝ} (h : ∀b,v b≤w b) :
    moment M U a v≤moment M U a w := by
  apply Real.log_le_log (log_pos_arg M pos a v)
  apply div_le_div_of_nonneg_right _ (positive_mass M pos a).le
  exact add_le_add (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h true)) (sum_nonneg (fun x _ => M.nonneg x)))
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (h false)) (sum_nonneg (fun x _ => M.nonneg x)))

theorem obstacle (pos : ∀x,0<M.mass x) {U : Finset X} (unk : ¬known M U) (a : Action M U)
    {x : ℝ} (xp : 0≤x) (v : Bool→ℝ)
    (ih : ∀b,Upper (fun n => sample M (child M U a.val b) n x) (v b)) :
    Upper (fun n => sample M U n x) (x+moment M U a v) := by
  intro z hz
  let e := (z-(x+moment M U a v))/3
  have ep : 0<e := by dsimp [e];linarith
  have p := (limit xp).eventually_lt_const (show x<x+e by linarith)
  filter_upwards [inside xp,p,ih true _ (show v true<v true+e by linarith),ih false _ (show v false<v false+e by linarith)] with n sz px T F
  have le := below M pos (show 0≤1/(n:ℝ) by positivity) (n*n) unk a (index n x) sz.le
  let v' (b : Bool) := sample M (child M U a.val b) n x
  have h : ∀b,v' b≤v b+e := by intro b;cases b <;> first | exact T.le | exact F.le
  have m := mono M pos a h
  rw [shift M pos] at m
  have form : sample M U n x≤price n x+moment M U a v' := by
    simpa [sample,price,moment,target,v',div_eq_inv_mul] using le
  dsimp only [e] at m px
  linarith

#print axioms obstacle
end QueryDiscount.GridObstacles
