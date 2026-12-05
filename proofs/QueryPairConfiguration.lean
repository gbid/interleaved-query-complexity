import QueryPairBellmanPhysical
import QueryPairBlockResponse
namespace QueryDiscount.PairCertificate
open Finset
open scoped BigOperators
noncomputable section
abbrev Config (m : ℕ) := Fin m→Record
def box {m} (g : Config m) i := cell (g i).masks
def total {m} (f : ℕ→ℝ) (g : Config m) := ∑i,f (g i).ix

private theorem update_map {I A B : Type} [DecidableEq I] (f : A→B) (g : I→A) (i : I) (v : A) :
    (fun j => f (Function.update g i v j))=Function.update (fun j => f (g j)) i (f v) := by
  funext j;by_cases h : j=i
  · subst j;simp
  · simp [Function.update_of_ne h]

theorem total_change {m} (f : ℕ→ℝ) (g : Config m) (i : Fin m) (v : Record) :
    total f (Function.update g i v)=total f g+(f v.ix-f (g i).ix) := by
  classical
  have H := update_map (fun v : Record => f v.ix) g i v
  unfold total
  rw [funext_iff] at H
  simp_rw [H]
  rw [sum_update_of_mem (mem_univ i),sdiff_singleton_eq_erase,←sum_erase_add univ _ (mem_univ i)]
  ring

theorem positive_local {m} (g : Config m) (i : Fin m) (p : 0<Cert.mass model (box g)) :
    0<weight (g i).masks := by
  by_contra! h
  have q := Nat.eq_zero_of_le_zero h
  have z : Cert.localMass model (box g i)=0 := by rw [box,physical_mass,q];norm_num
  have bad : Cert.mass model (box g)=0 := prod_eq_zero (mem_univ i) z
  linarith

theorem finite_certificate (δ : ℝ) (dp : 0<δ) : ∃a>0,∃l>0,∀m b (g : Config m) L,
    Cert.mass model (box g)*lower a l δ (total W g) (total K g) L b≤Cert.value model b (box g) := by
  classical
  obtain ⟨a,ap,l,lp,price⟩ := finite_prices δ dp
  refine ⟨a,ap,l,lp,fun m => ?_⟩
  apply certified_lower model box (total W) (total K) a l δ ap.le lp.le dp.le
  · intro g;apply sum_nonneg;intro i _;unfold K;positivity
  · intro g pos good
    apply sum_eq_zero
    intro i _
    have pw:= positive_local g i pos
    have done:= physical_known _ pw (good i)
    obtain ⟨pu,pv⟩ := (finite_cells.2.2.1 _).mp pw
    have z := final_states (g i).ix _ _ pu pv ((g i).matchState pw) done.1 done.2
    unfold W;rw [z];norm_num
  · intro g pos j
    rcases j with ⟨i,j⟩
    have pw := positive_local g i pos
    obtain ⟨child,q,inc,part,tot,ch,work,ent⟩ :=
      block_move a l δ ap.le lp.le dp.le price (g i) j pw
    let dest (y : Bool) : Config m := Function.update g i (child y)
    refine ⟨dest,source (g i) j,q,inc,?_,?_,tot,ch,?_,?_⟩
    · intro y;funext k
      by_cases h : k=i
      · subst k;simp only [box,dest,Function.update_self,Cert.next,model,part]
        exact finite_cells.2.1 _ _ _
      · simp [box,dest,Cert.next,Function.update_of_ne h]
    · intro y
      have loc : Cert.localMass model (cell (child y).masks) =
          Cert.localMass model (cell (g i).masks)*source (g i) j y := by
        rw [physical_mass,physical_mass,part];unfold source
        field_simp [show (weight (g i).masks:ℝ)≠0 by exact_mod_cast pw.ne'] <;> ring
      have H := update_map (fun u : Record => Cert.localMass model (cell u.masks)) g i (child y)
      unfold Cert.mass box
      simp only [dest,funext_iff] at H ⊢
      simp_rw [H]
      rw [prod_update_of_mem (mem_univ i),sdiff_singleton_eq_erase,←prod_erase_mul univ _ (mem_univ i),loc]
      ring
    · simp only [dest,total_change]
      convert work using 1
      apply sum_congr rfl;intro y _;congr 2;ring
    · simp only [dest,total_change]
      convert ent using 1
      apply sum_congr rfl;intro y _;congr 2;ring
#print axioms finite_certificate
end
end QueryDiscount.PairCertificate
