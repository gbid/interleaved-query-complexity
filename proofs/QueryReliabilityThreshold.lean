import QueryReliabilityProject
namespace QueryDiscount.Cert
open Finset
open scoped BigOperators
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
noncomputable def flat (M : Model X Q Z) := reweight M (fun _ => (Fintype.card X:ℝ)⁻¹) (fun _ => by positivity)
theorem flat_pos (M : Model X Q Z) (x) : 0<(flat M).mass x := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
theorem flat_norm (M : Model X Q Z) : ∑x,(flat M).mass x=1 := by simp [flat,reweight,Fintype.card_ne_zero]
theorem flat_link (M : Model X Q Z) (n b : ℕ) :
    (Fintype.card X:ℝ)⁻¹*C (flat M) n b≤err (copies M (Fin n)) b ∧
      (C (flat M) n b=0 → err (copies M (Fin n)) b=0) := by
  classical
  let U := flat M
  let N := copies U (Fin n)
  let L := copies M (Fin n)
  let p (v : Fin n→X) := N.mass v
  let S := fun _ : Fin n => (univ:Finset X)
  have positive (v) : 0<p v := by change 0<∏i,(flat M).mass (v i);exact prod_pos (fun i _ => flat_pos M (v i))
  have norm : ∑v,p v=1 := by
    change (∑v : Fin n→X,∏i,U.mass (v i))=1
    rw [←Fintype.prod_sum];simp [U,flat_norm]
  have loss_eq (T : Program (Fin n) Q Z) : loss U S T=∑v,p v*(1-successAt L v T) := by
    rw [show loss U S T=_ from root_loss U (flat_norm M) T]
    simp_rw [mul_sub,mul_one,sum_sub_distrib,norm]
    congr 1;simp only [successMass,blocks,Fintype.piFinset_univ]
    apply sum_congr rfl;intro v _
    change (if L.valid v (T.output L.test v) then p v else 0)=p v*_
    unfold successAt;split <;> simp
  constructor
  · apply weighted_game L b p (fun v => (positive v).le) norm id
    intro T cap;simp only [id_eq];rw [←loss_eq]
    exact physical_bound U (m:=(Fintype.card X:ℝ)⁻¹) (inv_nonneg.mpr (Nat.cast_nonneg _)) (fun _ => le_rfl) (flat_norm M) T b S (fun x _ => cap x)
  · intro zer
    obtain ⟨T,fit,d⟩ := decoder U b S
    have d0 : loss U S T≤0 := d.trans_eq zer
    rw [loss_eq] at d0
    have sure (v) : successAt L v T=1 := by
      have term (y) : 0≤p y*(1-successAt L y T) := by
        apply mul_nonneg (positive y).le;unfold successAt;split <;> norm_num
      have h := (single_le_sum (s:=univ) (fun y _ => term y) (mem_univ v)).trans d0
      by_contra no
      have fail : successAt L v T=0 := by unfold successAt at *;split <;> simp_all
      rw [fail] at h;linarith [positive v]
    let A : Lottery (Fin n×Q) (Fin n→Z) := ⟨Unit,univ,fun _ => 1,by simp,by simp,fun _ => T⟩
    have mem : 1∈guaranteedBudget L b := by
      refine ⟨A,fun _ _ x => fit x (by simp [S]),?_⟩
      intro x;simp [A,Lottery.mean,sure]
    have sup := le_csSup (budget_ceiling L b) mem
    exact le_antisymm (by change 1-sSup (guaranteedBudget L b)≤0;linarith) (err_bounds L b).1
end QueryDiscount.Cert
