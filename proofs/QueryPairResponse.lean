import QueryPairMoveTable
namespace QueryDiscount.PairCertificate
set_option maxHeartbeats 500000
theorem response (i : index) (S : Masks) (j : Ask) (pos : 0<weight S) (ok : fits i S) :
    (∀y,0<weight (split S j y) → fits i (split S j y)) ∨ Active i S j := by
  obtain ⟨pu,pv⟩ := (finite_cells.2.2.1 S).mp pos
  have t := List.all_eq_true.mp checked i.val (List.mem_range.mpr i.isLt)
  unfold checkNode at t
  have h := List.all_eq_true.mp (List.all_eq_true.mp t S.1 (List.mem_finRange _)) S.2 (List.mem_finRange _)
  rw [if_pos ⟨pu,pv,ok⟩] at h
  have jb : j.1∈[false,true] := by cases j.1 <;> simp
  have hq := List.all_eq_true.mp (List.all_eq_true.mp h j.1 jb) j.2 (List.mem_finRange _)
  change checkMove i S j=true at hq
  simp only [checkMove,Bool.or_eq_true] at hq
  rcases hq with hpass|hedge
  · simp only [passCheck,Bool.and_eq_true,decide_eq_true_eq,fast_eq] at hpass
    left;intro y;cases y
    · exact hpass.1
    · exact hpass.2
  · obtain ⟨e,he,hfit⟩ := List.any_eq_true.mp hedge
    simp only [edgeCheck,decide_eq_true_eq,fast_eq] at hfit
    exact Or.inr ⟨e,he,hfit⟩
#print axioms response
end QueryDiscount.PairCertificate
