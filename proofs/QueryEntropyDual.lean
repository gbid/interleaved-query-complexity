import QueryEntropyRaw

namespace QueryDiscount.EntropyDual
open Finset Set Cert GridRecursion GridObstacles EntropyActions EntropyRaw
open scoped BigOperators
variable {X Q Z : Type} [Fintype Q] [Fintype Z]

/-- Gibbs inequality without requiring positive tilted branch weights. -/
theorem gibbs_bound (p q v : Bool→ℝ) (pp : ∀b,0<p b) (qp : ∀b,0≤q b) (qn : (∑b,q b)=1) :
    (∑b,q b*v b)-(∑b,q b*Real.log (q b/p b))≤Real.log (∑b,p b*Real.exp (v b)) := by
  let Z := ∑b,p b*Real.exp (v b)
  have zp : 0<Z := sum_pos (fun b _ => mul_pos (pp b) (Real.exp_pos _)) Finset.univ_nonempty
  let r (b : Bool) := p b*Real.exp (v b)/Z
  have rp (b : Bool) : 0<r b := div_pos (mul_pos (pp b) (Real.exp_pos _)) zp
  have rn : (∑b,r b)=1 := by dsimp [r];rw [←sum_div];exact div_self zp.ne'
  have nonneg := entropy_nonneg r q rp rn qp qn
  have term (b) : q b*Real.log (q b/r b)=q b*(Real.log (q b/p b)-v b+Real.log Z) := by
    by_cases zero : q b=0
    · simp [zero]
    · rw [Real.log_div zero (rp b).ne',Real.log_div zero (pp b).ne']
      dsimp [r];rw [Real.log_div (mul_pos (pp b) (Real.exp_pos _)).ne' zp.ne',Real.log_mul (pp b).ne' (Real.exp_ne_zero _),Real.log_exp]
      ring
  simp_rw [term,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,←sum_mul,qn,one_mul] at nonneg
  change _≤Real.log Z;linarith

noncomputable def obstacle (M : Model X Q Z) (U) (a : Action M U) (x : ℝ) :=
  x+moment M U a (fun b => support M (child M U a.val b) x)

theorem forced_bound (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (U) (a : Action M U) {z : Point} (hz : z∈Forced M (body M) U a) (s : ℝ) (sp : 0≤s) :
    z.1*s-z.2≤obstacle M U a s := by
  obtain ⟨q,qp,qn,v,hv,w,c⟩ := hz
  let f (b : Bool) := support M (child M U a.val b) s
  have g := gibbs_bound (nom M U a) q f (nominal M pos a).1 qp qn
  have eq : moment M U a f=Real.log (∑b,nom M U a b*Real.exp (f b)) := by
    unfold moment nom;rw [Fintype.sum_bool,add_div,div_mul_eq_mul_div,div_mul_eq_mul_div]
  have localBound := sum_le_sum (s:=Finset.univ) (fun b _ => mul_le_mul_of_nonneg_left ((supports M pos exh _ s sp).1 (v b) (hv b)) (qp b))
  simp only [mul_add,sum_add_distrib] at c
  simp only [mul_sub,sum_sub_distrib,←mul_assoc,←sum_mul] at localBound
  change _≤s+moment M U a f;rw [eq]
  nlinarith [mul_le_mul_of_nonneg_right w sp]

theorem forced_iff (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (U) (a : Action M U) (z : Point) :
    z∈Forced M (body M) U a ↔ ∀s,0≤s → z.1*s-z.2≤obstacle M U a s := by
  refine ⟨fun h s sp => forced_bound M pos exh U a h s sp,?_⟩
  intro h;by_contra no
  let D := regions M pos exh
  have ax {w c : ℝ} (wl : w≤0) (cp : 0≤c) := axes M pos _ a (fun b => D.origin _) wl cp
  obtain ⟨s,sp,k,cap,out⟩ := EntropySeparation.separate _ (D.convex U a) (D.closed U a)
    (ax le_rfl le_rfl) (fun u hu => ax (neg_nonpos.mpr hu) le_rfl) (fun _ hu => ax le_rfl hu)
    (fun p hp => EntropyActions.cost M pos _ a (fun b => D.cost _) hp) z.1 z.2 no
  obtain ⟨v,hv,eq⟩ := gibbs M pos (body M) a s _ (fun b => (supports M pos exh _ s sp).2)
  have bound := h s sp;change _≤s+moment M U a _ at bound
  linarith [cap v hv]

/-- On the price half-line, the raw support is precisely the supremum of all
affine minorants of the first-action logmoment obstacles. -/
theorem envelope (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (U) (notDone : ¬known M U) (s : ℝ) :
    support M U s = sSup ((fun z : Point => z.1*s-z.2) ''
      {z : Point | ∀a : Action M U,∀x,0≤x → z.1*x-z.2≤obstacle M U a x}) := by
  let _ := exh U notDone
  have eq : body M U={z : Point | ∀a : Action M U,∀x,0≤x → z.1*x-z.2≤obstacle M U a x} := by
    ext z;rw [live M pos notDone];apply forall_congr';intro a;exact forced_iff M pos exh U a z
  rw [support,eq]

#print axioms gibbs_bound
#print axioms envelope
end QueryDiscount.EntropyDual
