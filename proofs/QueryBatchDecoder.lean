import QueryBatchPolicy

namespace QueryDiscount.BatchDecoder
open Finset Cert EnvelopeContact GridRecursion BatchPrice BatchPolicy
open scoped BigOperators
variable {X Q Z I : Type} [Fintype I] [DecidableEq I] [DecidableEq X]
  [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z]

theorem finite (M : Model X Q Z) (positive : ∀x,0<M.mass x)
    (exhaustive : ∀U,¬known M U → Nonempty (Action M U))
    {h : ℝ} (hm : 0≤h) (N d b : ℕ) (S : Box X I) (room : inventory S≤d)
    (j : ℕ) (hj : j≤N) : ∃ P : Program I Q Z,Batched M d b P ∧
      loss M S P≤bound M (profile M h N) h b j S := by
  classical
  let v := profile M h N
  have pos := profile_nonneg M positive hm N
  have base0 (V : Box X I) (k : ℕ) : stop M V≤bound M v h 0 k V := by
    rw [bound_eq]
    apply (stop_bounds M V).2.trans
    apply le_mul_of_one_le_right (mass_pos M V)
    apply Real.one_le_exp
    simpa using sum_nonneg (s:=univ) (fun i _ => pos (V i) k)
  induction d using Nat.strong_induction_on generalizing b S j with
  | h d ih =>
    by_cases done : good M S
    · obtain ⟨z,upper⟩ := leaf_decoder M S
      refine ⟨.leaf z,.stop _ _ _,upper.trans ?_⟩
      rw [stop,if_pos done,bound_eq]
      exact mul_nonneg (mass_pos M S) (Real.exp_nonneg _)
    · have act : ∃i,¬known M (S i) := by simpa [good] using done
      let C (i : I) (r : ℕ) := ∃a : Action M (S i), Contact M v h r (S i) a.val
      have dead (i) (no : ¬¬known M (S i)) (k : ℕ) : v (S i) k=0 := by
        dsimp [v];rw [profile_eq];simp [step,not_not.mp no]
      obtain ⟨r,hr,best,i,_,a,ac⟩ := left_contact N (fun i => v (S i)) (h*b)
        (fun i => ¬known M (S i)) act C dead
        (fun i ai l hl => strict_shape M positive exhaustive hm N (S i) ai l hl)
      let full := (univ.filter (fun k => S k=S i)).toList
      let l := full.take b
      have full_mem (k : I) : k∈full ↔ S k=S i := by simp [full]
      have full_nd : full.Nodup := nodup_toList _
      have distinct : l.Nodup := full_nd.take
      have length : l.length≤b := by simp [l]
      have contact (k) (hk : k∈l) : Contact M v h r (S k) a.val := by
        rw [(full_mem k).mp (List.mem_of_mem_take hk)];exact ac
      have compare : bound M v h b r S≤bound M v h b j S := by
        rw [bound_eq,bound_eq]
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (best j hj)) (mass_pos _ _)
      have split : (child M (S i) a.val true).card+(child M (S i) a.val false).card=(S i).card := by
        simpa only [child,Bool.eq_false_iff] using card_filter_add_card_filter_not (s:=S i) (fun x => M.test a.val x=true)
      have nontriv : 1<(S i).card := by have ht:=a.property true;have hf:=a.property false;omega
      have counted : (S i).card-1 ≤ inventory S := by
        apply single_le_sum (f:=fun U : Finset X => U.card-1) (fun _ _ => Nat.zero_le _)
        exact mem_image_of_mem S (mem_univ i)
      cases d with
      | zero => omega
      | succ e =>
        have future (T : Box X I) : ∃P : Program I Q Z, Reach M a.val l S T →
            Batched M e (b-l.length) P ∧ loss M T P≤bound M v h (b-l.length) r T := by
          by_cases reached : Reach M a.val l S T
          · by_cases enough : full.length≤b
            · have same : l=full := List.take_of_length_le enough
              have less := reach_inventory M S T i a full_nd full_mem (same ▸ reached)
              obtain ⟨P,valid,err⟩ := ih e (by omega) (b-l.length) T (by omega) r hr
              exact ⟨P,fun _ => ⟨valid,err⟩⟩
            · have empty : b-l.length=0 := by simp [l];omega
              obtain ⟨z,upper⟩ := leaf_decoder M T
              exact ⟨.leaf z,fun _ => ⟨.stop _ _ _,empty ▸ upper.trans (base0 T r)⟩⟩
          · exact ⟨.leaf (fun _ => Classical.choice ‹Nonempty Z›),fun v => False.elim (reached v)⟩
        choose K kk using future
        refine ⟨commit M a.val l S K,.ask _ _ _ _ distinct length (fun T hit => (kk T hit).1),?_⟩
        apply (loss_bound M a.val l S K _ (fun T hit => (kk T hit).2)).trans
        rw [simultaneous M v h r a.val l distinct S contact (b-l.length),Nat.sub_add_cancel length]
        exact compare

theorem root (M : Model X Q Z) (positive : ∀x,0<M.mass x)
    (exhaustive : ∀U,¬known M U → Nonempty (Action M U)) (norm : ∑x,M.mass x=1)
    {h : ℝ} (hm : 0≤h) (N b n j : ℕ) (hj : j≤N) :
    ∃P : Program (Fin n) Q Z, Batched M (Fintype.card X-1) b P ∧
      (∀x,P.depth (copies M (Fin n)).test x≤b) ∧
      1-successMass (copies M (Fin n)) (blocks univ n) P ≤
        Real.exp (n*profile M h N univ j-(h*b)*j) := by
  classical
  let S := fun _ : Fin n => (univ : Finset X)
  have room : inventory S ≤ Fintype.card X-1 := by
    by_cases hn : Nonempty (Fin n)
    · let _ := hn
      simp [inventory,S,Finset.image_const,univ_nonempty]
    · have empty : (univ : Finset (Fin n))=∅ := by
        exact eq_empty_iff_forall_notMem.mpr (fun x _ => hn ⟨x⟩)
      simp [inventory,S,empty]
  obtain ⟨P,r,err⟩ := finite M positive exhaustive hm N (Fintype.card X-1) b S room j hj
  refine ⟨P,r,cap M r,?_⟩
  rw [←root_loss M norm P]
  apply err.trans
  rw [bound_eq];simp [S,mass,localMass,norm]

#print axioms finite
#print axioms root
end QueryDiscount.BatchDecoder
