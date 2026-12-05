import QueryBooleanLiftUpper
namespace QueryDiscount.BooleanLift
open Finset PairCertificate
open scoped BigOperators
noncomputable section

def marginal (p : Cert.Law (Fin 4×Bool)) : Cert.Law (Fin 4) where
  p x := ∑z,p.p (x,z)
  nn _ := sum_nonneg (fun _ _ => p.nn _)
  norm := by simpa only [Fintype.sum_prod_type] using p.norm

theorem marginalize (p : Cert.Law (Fin 4×Bool)) (n : ℕ) (g : Raw n→ℝ) :
    (∑v : Bits n,(∏i,p.p (v i))*g (hidden v))=∑x : Raw n,(∏i,(marginal p).p (x i))*g x := by
  let e := Equiv.arrowProdEquivProdArrow (Fin n) (fun _ => Fin 4) (fun _ => Bool)
  let f (z : Raw n×(Fin n→Bool)) := (∏i,p.p (z.1 i,z.2 i))*g z.1
  change (∑v, f (e v))=_
  rw [e.sum_comp f,Fintype.sum_prod_type]
  apply sum_congr rfl;intro x _
  change (∑tags : Fin n→Bool,(∏i,p.p (x i,tags i))*g x)=_
  rw [←sum_mul]
  congr 1
  have h := prod_univ_sum (fun _ : Fin n => (univ:Finset Bool)) (fun (i : Fin n) (z : Bool) => p.p (x i,z))
  simpa only [Fintype.piFinset_univ,marginal] using h.symm

theorem known_boolean (p : Cert.Law (Fin 4×Bool)) (n : ℕ) :
    ∃A : Program n,(∀v,A.depth probe v≤⌊(14931/5000:ℝ)*n⌋₊) ∧
      (∑v : Bits n,(∏i,p.p (v i))*loss A v)≤Real.exp (-(489/10000:ℝ)*n) := by
  obtain ⟨T,bd,err⟩ := PairCertificate.separation.1 (marginal p) n
  refine ⟨extend T,?_,?_⟩
  · intro v;rw [extend_depth]
    apply Nat.le_floor
    have d := (Nat.cast_le.mpr (bd (hidden v)) : (T.depth letterTest (hidden v):ℝ)≤_)
    have floor := Nat.floor_le (show 0≤(9931/5000:ℝ)*n by positivity)
    push_cast;linarith
  · apply le_trans (sum_le_sum (s:=univ) (fun v _ => mul_le_mul_of_nonneg_left (extend_loss T v) (prod_nonneg fun i _ => p.nn _))) _
    rwa [marginalize p n (wordLoss T)] 
#print axioms known_boolean
end
end QueryDiscount.BooleanLift
