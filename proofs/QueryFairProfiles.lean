import QueryFairCertificate
namespace QueryDiscount.Fair
open Finset
open scoped BigOperators
def count (U : Finset X) (T : Tree Q Bool) (k : ℕ) := ∑ x∈U,if T.depth test x≤k then 1 else 0
theorem cover (T : Tree Q Bool) (s : S) (ex : ∀x∈set s,T.output test x=ans x) :
    ∃r,∀k : Fin 6,count (set s) T k≤bound s r k := by
  induction T generalizing s with
  | leaf z =>
    refine ⟨false,fun k => ?_⟩
    simpa [count,Tree.depth] using leaf_spec s z (fun x hx => (ex x hx).symm) k
  | ask q a b ia ib =>
    by_cases newq : digit s q=2
    · have sub (v : Bool) (x : X) (hx : x∈set (step s q v)) : x∈set s ∧ test q x=v := by
        rwa [child_set s q v newq,mem_filter] at hx
      obtain ⟨u,hu⟩ := ia (step s q true) (fun x hx => by
        obtain ⟨mem,eq⟩ := sub _ x hx;simpa [Tree.output,eq] using ex x mem)
      obtain ⟨v,hv⟩ := ib (step s q false) (fun x hx => by
        obtain ⟨mem,eq⟩ := sub _ x hx;simpa [Tree.output,eq] using ex x mem)
      obtain ⟨r,m⟩ := jet s q newq u v
      refine ⟨r,fun k => ?_⟩
      cases k using Fin.cases with
      | zero => simp [count,Tree.depth]
      | succ k =>
        have eq : count (set s) (.ask q a b) (k.val+1)=count (set (step s q true)) a k+count (set (step s q false)) b k := by
          simp only [count,child_set _ _ _ newq,sum_filter,←sum_add_distrib]
          apply sum_congr rfl;intro x _;cases h : test q x <;> simp [Tree.depth,h]
        exact eq ▸ (add_le_add (hu k.castSucc) (hv k.castSucc)).trans (m k)
    · have eq := fixed s q newq
      cases h : decide (digit s q=1) with
      | false =>
        obtain ⟨r,hr⟩ := ib s (fun x hx => by simpa [Tree.output,eq x hx,h] using ex x hx)
        refine ⟨r,fun k => le_trans ?_ (hr k)⟩
        apply sum_le_sum;intro x hx;simp only [Tree.depth,eq x hx,h,Bool.false_eq_true,ite_false]
        split_ifs <;> omega
      | true =>
        obtain ⟨r,hr⟩ := ia s (fun x hx => by simpa [Tree.output,eq x hx,h] using ex x hx)
        refine ⟨r,fun k => le_trans ?_ (hr k)⟩
        apply sum_le_sum;intro x hx;simp only [Tree.depth,eq x hx,h,ite_true]
        split_ifs <;> omega

theorem physical_profiles (T : Tree Q Bool) (ex : ∀x,T.output test x=ans x) :
    ∃r,∀k : Fin 6,count univ T k≤bound 242 r k := by
  obtain ⟨r,hr⟩ := cover T 242 (fun x _ => ex x);exact ⟨r,fun k => by simpa [total] using hr k⟩
#print axioms physical_profiles
end QueryDiscount.Fair
