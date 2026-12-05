import QueryDeadlineConvolution
namespace QueryDiscount.Deadline
open Finset Cert
open scoped BigOperators
variable {X Q Z I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Q] [Fintype Z]
noncomputable def F (M : Model X Q Z) (S : Box X I) (b : ℕ) := mass M S-Cert.value M b S
theorem Fnon (M : Model X Q Z) (S : Box X I) (b) : 0≤F M S b := sub_nonneg.mpr (bounds M b S).2
theorem Fmono (M : Model X Q Z) (S : Box X I) : Monotone (F M S) := fun _ _ h => sub_le_sub_left (antitone M S h) _
theorem atoms (M : Model X Q Z) (S : Box X I) (b) : 0≤jump (F M S) b := jump_pos (Fnon M S 0) (Fmono M S) b
theorem Fstep (M : Model X Q Z) (S : Box X I) (j : I×Q) (b) :
    F M (next M S j true) b+F M (next M S j false) b≤F M S (b+1) := by
  unfold F;linarith [mass_split M S j,split M b S j]
theorem stopped (M : Model X Q Z) (S : Box X I) (T : Box X J) (b) :
    mass M (join S T)-conv (F M S) (F M T) b ≤ stop M (join S T) := by
  have lower : (F M S 0)*(F M T 0)≤conv (F M S) (F M T) b := by
    rw [sum_jumps]
    have h := single_le_sum (f:=fun i => F M S (b-i)*jump (F M T) i)
      (fun i _ => mul_nonneg (Fnon _ _ _) (atoms _ _ _)) (show 0∈range (b+1) by simp)
    simpa [jump] using (mul_le_mul_of_nonneg_right (Fmono M S (Nat.zero_le b)) (Fnon M T 0)).trans (by simpa [jump] using h)
  by_cases g : good M (join S T)
  · obtain ⟨gs,gt⟩ := (good_join M S T).mp g
    simp [F,Cert.value,stop,gs,gt] at lower
    simpa [stop,g,mass_join] using sub_nonpos.mpr lower
  · have zero := (mul_nonneg (Fnon M S 0) (Fnon M T 0)).trans lower
    simp [stop,g,zero]
theorem tensor (M : Model X Q Z) (S : Box X I) (T : Box X J) (b : ℕ) :
    F M (join S T) b≤conv (F M S) (F M T) b := by
  induction b generalizing S T with
  | zero => exact sub_le_comm.mp (stopped M S T 0)
  | succ k ih =>
    apply sub_le_comm.mp
    apply floor_value _ _ _ (stopped M S T _)
    rintro ⟨i|j,q⟩
    · simp only [next_join_left]
      have h := (add_le_add (ih (next M S (i,q) true) T) (ih (next M S (i,q) false) T)).trans
        (split_le (atoms M T) (Fnon M S 0) (Fstep M S (i,q)) k)
      simp only [F,mass_join] at h ⊢
      have mass_eq := congrArg (fun u => u*mass M T) (mass_split M S (i,q))
      simp only [add_mul] at mass_eq;linarith
    · simp only [next_join_right]
      have h := add_le_add (ih S (next M T (j,q) true)) (ih S (next M T (j,q) false))
      rw [comm (F M S),comm (F M S)] at h
      have w := h.trans (split_le (atoms M S) (Fnon M T 0) (Fstep M T (j,q)) k)
      rw [comm (F M T) (F M S)] at w
      simp only [F,mass_join] at w ⊢
      have mass_eq := congrArg (fun u => mass M S*u) (mass_split M T (j,q))
      simp only [mul_add] at mass_eq;linarith
#print axioms tensor
end QueryDiscount.Deadline
