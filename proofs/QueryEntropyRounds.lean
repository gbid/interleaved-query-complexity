import QueryEntropyGridConvergence
import QueryBatchDecoder

namespace QueryDiscount.EntropyRounds
open Finset Filter Set Cert GridSupport GridRecursion GridLines EntropyActions EntropyRaw EntropyProgram BatchPolicy
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

/-- Every exponent strictly below the one-row entropy value is operationally
attained with a deterministic cap on the number of adaptive parallel rounds. -/
theorem deadline (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (norm : ∑x,M.mass x=1) {t κ : ℝ} (tp : 0≤t) (feas : ∃c : ℝ,(t,c)∈body M Finset.univ)
    (below : κ<EntropyRawRate.value M t) :
    ∃N,∀n≥N,∃P : Program (Fin n) Q Z, BatchPolicy.Batched M (Fintype.card X-1) ⌊t*n⌋₊ P ∧
      (∀x,P.depth (copies M (Fin n)).test x≤⌊t*n⌋₊) ∧
      1-successMass (copies M (Fin n)) (blocks univ n) P ≤ Real.exp (-κ*n) := by
  classical
  let D := (fun s : ℝ => s*t-support M Finset.univ s) '' Set.Ici 0
  have kd : κ<sSup D := by change κ<dual M t;rw [←(duality M pos exh t feas).2];exact below
  obtain ⟨_,⟨s,sp,rfl⟩,sk⟩ := exists_lt_of_lt_csSup (s:=D) ⟨_,(0:ℝ),Set.mem_Ici.mpr le_rfl,rfl⟩ kd
  have L := ((GridSupport.limit sp).mul_const t).sub (QueryDiscount.EntropyGridConvergence.limit M pos exh Finset.univ s sp)
  obtain ⟨m,hm,early⟩ := ((L.eventually_const_lt sk).and (inside sp)).exists
  have ok : κ<price m s*t-sample M Finset.univ m s := hm
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((((GridSupport.limit tp).const_mul (price m s)).sub_const (sample M Finset.univ m s)).eventually_const_lt ok)
  refine ⟨max N 1,fun n large => ?_⟩
  have np : 0<(n:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨P,par,cap,loss⟩ := BatchDecoder.root M pos exh norm (show 0≤1/(m:ℝ) by positivity)
    (m*m) ⌊t*n⌋₊ n (index m s) early.le
  refine ⟨P,par,cap,loss.trans (Real.exp_le_exp.mpr ?_)⟩
  have bound := mul_lt_mul_of_pos_right (hn n (le_trans (le_max_left ..) large)) np
  change κ*n < (price m s*((⌊t*n⌋₊:ℝ)/n)-sample M Finset.univ m s)*n at bound
  rw [sub_mul,mul_assoc,div_mul_cancel₀ _ np.ne'] at bound
  simp only [price,sample,div_eq_inv_mul,one_div,mul_one] at bound ⊢
  linarith

#print axioms deadline
end QueryDiscount.EntropyRounds
