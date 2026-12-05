import QueryBooleanLiftCells
namespace QueryDiscount.BooleanLift
open Finset PairCertificate
open scoped BigOperators

theorem simulate_ok {n} (T : Program n) (s : SBox n) (j : Keys n) (x : Raw n) (mem : ∀i,x i∈s i) :
    (simulate s j T).output letterTest x=(fun i => result (x i)) ∧
    ((simulate s j T).depth letterTest x+n≤T.depth probe (plant x)+num j ∨
      ∃i,∃a∈s i,result a∉j i ∧ T.output probe (plant x)=T.output probe (flip x i a)) := by
  induction T generalizing s j with
  | leaf z =>
    refine ⟨finish_ans _ _ mem,?_⟩
    by_cases good : ∀i,(s i).image result⊆j i
    · exact Or.inl (by simpa only [simulate,Tree.depth,zero_add] using finish_ok _ _ _ mem good)
    · right
      by_contra! h
      apply good;intro i z hz
      obtain ⟨a,ma,rfl⟩ := mem_image.mp hz
      by_contra miss
      exact h i a ma miss rfl
  | ask iq A B u v =>
    obtain ⟨i,q⟩ := iq
    cases q with
    | inl a =>
      have invoke (y : Bool) (C : Program n) (H :
          (simulate (keep s i a y) j C).output letterTest x=(fun i => result (x i)) ∧
          ((simulate (keep s i a y) j C).depth letterTest x+n≤C.depth probe (plant x)+num j ∨
          ∃k,∃v∈keep s i a y k,result v∉j k ∧ C.output probe (plant x)=C.output probe (flip x k v)))
          (e : eqProbe a (x i)=y) :
          (simulate (keep s i a y) j C).output letterTest x=(fun i => result (x i)) ∧
          ((simulate (keep s i a y) j C).depth letterTest x+1+n≤C.depth probe (plant x)+1+num j ∨
          ∃k,∃v∈s k,result v∉j k ∧ probe (i,.inl a) (flip x k v)=y ∧
            C.output probe (plant x)=C.output probe (flip x k v)) := by
        refine ⟨H.1,?_⟩
        rcases H.2 with cost|⟨k,v,mv,no,same⟩
        · exact Or.inl (by omega)
        · obtain ⟨mv',re⟩ := keep_imp s x i k a v (e ▸ mv)
          exact Or.inr ⟨k,v,mv',no,re.trans e,same⟩
      cases h : eqProbe a (x i) with
      | false =>
        obtain ⟨out,cost|⟨k,w,mw,no,re,same⟩⟩ := invoke false B (v _ _ (h ▸ keep_mem s x mem i a)) h
        · exact ⟨by simpa [simulate,Tree.output,letterTest,h] using out,
             Or.inl (by simpa [simulate,Tree.depth,letterTest,probe,plant,h] using cost)⟩
        · refine ⟨by simpa [simulate,Tree.output,letterTest,h] using out,Or.inr ⟨k,w,mw,no,?_⟩⟩
          have hp : probe (i,.inl a) (plant x)=false := h
          simpa only [Tree.output,hp,re,Bool.false_eq_true,ite_false] using same
      | true =>
        obtain ⟨out,cost|⟨k,w,mw,no,re,same⟩⟩ := invoke true A (u _ _ (h ▸ keep_mem s x mem i a)) h
        · exact ⟨by simpa [simulate,Tree.output,letterTest,h] using out,
             Or.inl (by simpa [simulate,Tree.depth,letterTest,probe,plant,h] using cost)⟩
        · refine ⟨by simpa [simulate,Tree.output,letterTest,h] using out,Or.inr ⟨k,w,mw,no,?_⟩⟩
          have hp : probe (i,.inl a) (plant x)=true := h
          simpa only [Tree.output,hp,re,ite_true] using same
    | inr k =>
      obtain ⟨out,cost|⟨h,a,ma,miss,same⟩⟩ := v s (mark j i k) mem
      · refine ⟨out,Or.inl ?_⟩
        simp only [simulate,Tree.depth,probe,plant,Bool.false_and,Bool.false_eq_true,ite_false]
        have := mark_num j i k;omega
      · have ⟨miss',re⟩ := mark_imp j x i h k a miss
        refine ⟨out,Or.inr ⟨h,a,ma,miss',?_⟩⟩
        have hp : probe (i,.inr k) (plant x)=false := rfl
        simpa only [Tree.output,hp,re,Bool.false_eq_true,ite_false] using same

#print axioms simulate_ok
end QueryDiscount.BooleanLift
