import QueryPairBellman
import QueryCertPhysical
namespace QueryDiscount.PairCertificate
open Finset Cert
open scoped BigOperators
noncomputable section
variable {X Q Z I G : Type} [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Z]

/-- A local response to every physical probe suffices at all finite caps. The
auxiliary record may depend on the complete sequence of earlier probes. -/
theorem certified_lower (M : Model X Q Z) (box : G→Cert.Box X I) (W K : G→ℝ)
    (a l δ : ℝ) (ap : 0≤a) (lp : 0≤l) (dp : 0≤δ) (kp : ∀g,0≤K g)
    (doneState : ∀g,0<Cert.mass M (box g) → good M (box g) → W g=0)
    (move : ∀g,0<Cert.mass M (box g) → ∀j : I×Q,
      ∃ (child : Bool→G) (p q h : Bool→ℝ),
        (∀y,box (child y)=next M (box g) j y) ∧
        (∀y,Cert.mass M (box (child y))=Cert.mass M (box g)*p y) ∧
        (∑y,q y)=1 ∧ (∀y,p y*Real.exp (h y)=q y) ∧
        (∑y,q y*Real.exp (-a*(W (child y)-W g+1+δ)))≤1 ∧
        (∑y,q y*Real.exp (l*(h y+K (child y)-K g-δ)))≤1) :
    ∀ b g L,Cert.mass M (box g)*lower a l δ (W g) (K g) L b≤Cert.value M b (box g) := by
  classical
  have stopLe (b g L) : Cert.mass M (box g)*lower a l δ (W g) (K g) L b≤stop M (box g) := by
    by_cases h : 0<Cert.mass M (box g)
    · by_cases d : good M (box g)
      · rw [stop,if_pos d,doneState g h d]
        exact mul_nonpos_of_nonneg_of_nonpos h.le (settled_lower a l δ (K g) L b ap dp)
      · rw [stop,if_neg d]
        exact mul_le_of_le_one_right h.le (stopped a l δ _ _ _ _ lp dp (kp _))
    · have eq := le_antisymm (le_of_not_gt h) (mass_pos M (box g))
      rw [eq,zero_mul];exact (stop_bounds ..).1
  intro b
  induction b with
  | zero => intro g L;exact stopLe 0 g L
  | succ b ih =>
    intro g L
    apply floor_value _ _ _ (stopLe (b+1) g L)
    intro j
    by_cases hg : 0<Cert.mass M (box g)
    · obtain ⟨child,p,q,h,boxEq,massEq,tot,ch,work,ent⟩ := move g hg j
      have u := one_step p q h (fun y => W (child y)) (fun y => K (child y))
        a l δ (W g) (K g) L b tot ch work ent
      apply (mul_le_mul_of_nonneg_left u hg.le).trans
      rw [mul_sum]
      simp_rw [←mul_assoc,←massEq]
      have children := sum_le_sum (s:=univ) (fun y _ => ih (child y) (L-h y))
      rw [Fintype.sum_bool] at children ⊢
      simpa only [boxEq,Fintype.sum_bool] using children
    · have eq := le_antisymm (le_of_not_gt hg) (mass_pos M (box g))
      rw [eq,zero_mul];exact add_nonneg (bounds ..).1 (bounds ..).1
#print axioms certified_lower
end
end QueryDiscount.PairCertificate
