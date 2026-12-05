import QueryGridSupport
import QueryGridRecursion

namespace QueryDiscount.GridGeometry
open Finset Cert GridRecursion GridMinorant GridSupport
open scoped BigOperators
variable {X Q Z : Type} [Fintype Q] [Fintype Z]
variable (M : Model X Q Z) (pos : ∀x,0<M.mass x)
variable (exh : ∀U,¬known M U → Nonempty (Action M U))

include pos
theorem below {h : ℝ} (hp : 0≤h) (N : ℕ) {U : Finset X} (unk : ¬known M U)
    (a : Action M U) (j : ℕ) (jn : j≤N) : profile M h N U j ≤
      target M h U (fun V _ => profile M h N V) j a := by
  classical
  let _ : Nonempty (Action M U) := ⟨a⟩
  let f (k : ℕ) := univ.inf' (univ_nonempty (α:=Action M U)) (target M h U (fun V _ => profile M h N V) k)
  have hn (k : ℕ) (_ : k≤N) : 0 ≤ f k := le_inf' _ _ (fun b _ =>
    target_nonneg M pos hp U _ (fun V _ => profile_nonneg M pos hp N V) k b)
  calc
    _ = hull N f j := by rw [profile_eq];simp [step,unk,show Nonempty (Action M U) from inferInstance,f]
    _ ≤ f j := (feasible hn).1 j jn
    _ ≤ _ := inf'_le _ (mem_univ a)

include exh
theorem convex {h : ℝ} (hp : 0≤h) (N : ℕ) (U : Finset X) :
    ∀j,0<j → j<N → 2*profile M h N U j≤profile M h N U (j-1)+profile M h N U (j+1) := by
  classical
  by_cases z : known M U
  · have eq : profile M h N U=fun _ => 0 := by rw [profile_eq];simp [step,z]
    simp [eq]
  · let _ := exh U z
    let f (k : ℕ) := univ.inf' (univ_nonempty (α:=Action M U)) (target M h U (fun V _ => profile M h N V) k)
    have hn (k : ℕ) (_ : k≤N) : 0 ≤ f k := le_inf' _ _ (fun a _ =>
      target_nonneg M pos hp U _ (fun V _ => profile_nonneg M pos hp N V) k a)
    have eq : profile M h N U=hull N f := by rw [profile_eq];simp [step,z,show Nonempty (Action M U) from inferInstance,f]
    rw [eq];exact (feasible hn).2

theorem upper {h : ℝ} (hp : 0≤h) (N j : ℕ) (jn : j≤N) (U : Finset X) :
    profile M h N U j≤U.card*(h*j) := by
  induction U using (measure (fun U : Finset X => U.card)).wf.induction with
  | h U ih =>
    classical
    by_cases z : known M U
    · rw [profile_eq];simp [step,z];positivity
    · let a := Classical.choice (exh U z)
      have live := positive_mass M pos a
      let v := ((U.card:ℝ)-1)*(h*j)
      have hpj := mul_nonneg hp (Nat.cast_nonneg j)
      have ch (b : Bool) : profile M h N (child M U a.val b) j≤v := by
        have less := a.property b
        have cast : ((child M U a.val b).card:ℝ)+1≤U.card := by exact_mod_cast less
        exact (ih _ less).trans (mul_le_mul_of_nonneg_right (by linarith) hpj)
      have term (b : Bool) := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (ch b))
        (show 0≤localMass M (child M U a.val b) from sum_nonneg (fun x _ => M.nonneg x))
      have cmp := add_le_add (term true) (term false)
      rw [←add_mul,mass_partition] at cmp
      have frac := (div_le_iff₀ live).mpr (cmp.trans_eq (mul_comm ..))
      apply (below M pos hp N z a j jn).trans
      unfold target
      have logbound : Real.log ((localMass M (child M U a.val true)*Real.exp (profile M h N (child M U a.val true) j)
        +localMass M (child M U a.val false)*Real.exp (profile M h N (child M U a.val false) j))/localMass M U)≤v := by
        apply le_of_not_gt;intro bad
        have big := Real.exp_lt_exp.mpr bad
        rw [Real.exp_log] at big
        · exact (not_lt_of_ge frac) big
        · apply div_pos _ live
          have low (b : Bool) := le_mul_of_one_le_right
            (show 0≤localMass M (child M U a.val b) from sum_nonneg (fun x _ => M.nonneg x))
            (Real.one_le_exp (profile_nonneg M pos hp N (child M U a.val b) j))
          exact live.trans_le ((mass_partition M U a.val).symm.le.trans (add_le_add (low true) (low false)))
      dsimp [v] at logbound;linarith

#print axioms below
#print axioms convex
#print axioms upper
end QueryDiscount.GridGeometry
