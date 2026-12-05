import QueryHardPrior
namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Fintype Q] [Fintype Z] [Nonempty Z]

theorem failure_prior (M : Model X Q Z) (mp : ∀x,0<M.mass x) (mn : ∑x,M.mass x=1)
    (ν : X→ℝ) (vp : ∀x,0<ν x) (vn : ∑x,ν x=1) (t K : ℝ) (tp : 0≤t)
    (cost : ∀ T : Tree Q Z, exactOn (reweight M ν (fun x => (vp x).le)) univ T →
        t<expected (reweight M ν (fun x => (vp x).le)) univ T)
    (entropy : (∑x,ν x*Real.log (ν x/M.mass x))<K) :
    ∃ ρ σ : ℝ,0≤ρ ∧ ρ<1 ∧ 0≤σ ∧ σ<1 ∧ ∀n : ℕ,
      (1-ρ^n-σ^n)*Real.exp (-K*n)≤1-bestSuccess M t n := by
  classical
  let R := reweight M ν (fun x => (vp x).le)
  let d x := Real.log (ν x/M.mass x)
  obtain ⟨ρ,rp,rs,hard⟩ := strong_converse R univ vn t cost
  obtain ⟨s,small,sp⟩ := ((moment_small univ ν d vn entropy).and
    (show ∀ᶠ s in 𝓝[>] (0:ℝ),0<s from self_mem_nhdsWithin)).exists
  let σ := ∑ x,ν x*Real.exp (s*(d x-K))
  refine ⟨ρ,σ,rp,rs,sum_nonneg (fun x _ => mul_nonneg (vp _).le (Real.exp_nonneg _)),small,?_⟩
  intro n
  let N := copies M (Fin n)
  let V := copies R (Fin n)
  let inv := Real.exp (-K*n)
  have tail := independent_tail n (fun _ => (univ:Finset X)) (fun _ => ν) (fun _ => d)
    (fun _ x => (vp x).le) K (ρ:=σ) sp.le (fun _ => le_rfl)
  simp only [Fintype.piFinset_univ] at tail
  have vnorm : (∑x : Fin n→X,V.mass x)=1 := by
    change (∑x : Fin n→X,∏ i,ν (x i))=1;rw [←Fintype.prod_sum];simp [vn]
  have mnorm : (∑x : Fin n→X,N.mass x)=1 := by
    change (∑x : Fin n→X,∏ i,M.mass (x i))=1;rw [←Fintype.prod_sum];simp [mn]
  have rel (x : Fin n→X) : V.mass x=N.mass x*Real.exp (∑i,d (x i)) := by
    simp only [d,Real.exp_sum,Real.exp_log (div_pos (vp _) (mp _))]
    change (∏ i,ν (x i))=(∏ i,M.mass (x i))*∏ i,_
    rw [←prod_mul_distrib];apply prod_congr rfl;intro i _
    field_simp [(mp _).ne']
  have each (z : ℝ) (hz : z∈achievable M t n) : (1-ρ^n-σ^n)*inv≤1-z := by
    obtain ⟨T,fit,rfl⟩ := hz
    have H := hard n T
    rw [←capped V _ T (t*n) (fun x _ => fit x)] at H
    simp only [Fintype.piFinset_univ,successMass] at H
    have one (x : Fin n→X) : V.mass x ≤ accepted V T x+
        (if K*n<∑i,d (x i) then ∏i,ν (x i) else 0)+
        Real.exp (K*n)*(N.mass x-accepted N T x) := by
      by_cases good : V.valid x (T.output V.test x)=true
      · have g : N.valid x (T.output N.test x)=true := good
        simp only [accepted,good,g,ite_true,sub_self,mul_zero,add_zero]
        apply le_add_of_nonneg_right;split <;> first | exact (prod_nonneg fun _ _ => (vp _).le) | exact le_rfl
      · have g : ¬ N.valid x (T.output N.test x)=true := good
        simp only [accepted,good,g,Bool.false_eq_true,ite_false,sub_zero,zero_add];split
        · apply le_add_of_nonneg_right;exact mul_nonneg (Real.exp_nonneg _) (N.nonneg _)
        · rename_i low;rw [zero_add,rel,mul_comm (Real.exp _)]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (le_of_not_gt low)) (N.nonneg _)
    have agg := sum_le_sum (s:=univ) (fun x _ => one x)
    rw [vnorm,sum_add_distrib,sum_add_distrib,←mul_sum,sum_sub_distrib,mnorm] at agg
    have le : 1-ρ^n-σ^n≤Real.exp (K*n)*(1-∑x,accepted N T x) := by linarith
    have e : Real.exp (K*n)*inv=1 := by dsimp [inv];rw [←Real.exp_add];convert Real.exp_zero using 2;ring
    apply (mul_le_mul_of_nonneg_right le (Real.exp_nonneg _)).trans_eq
    rw [mul_right_comm,e,one_mul];simp [N,successMass,blocks]
  have upper : bestSuccess M t n≤1-(1-ρ^n-σ^n)*inv := csSup_le
    (achieved_nonempty M (Classical.choice ‹Nonempty Z›) tp n) (fun z hz => by linarith [each z hz])
  linarith
#print axioms failure_prior
end QueryDiscount
