import QueryEntropyActions
import Mathlib.Topology.Algebra.Group.Pointwise

namespace QueryDiscount.EntropyCore
open Finset Set EntropyActions
open scoped BigOperators Pointwise

def dom (K : Set Point) : Set Point := {z | ∃p∈K,z.1≤p.1 ∧ p.2≤z.2}

theorem closed {K : Set Point} (h : IsCompact K) : IsClosed (dom K) := by
  let T : Set Point := Set.Iic 0 ×ˢ Set.Ici 0
  have eq : dom K=K+T := by
    ext z
    constructor
    · rintro ⟨p,hp,w,c⟩
      exact ⟨p,hp,z-p,⟨sub_nonpos.mpr w,sub_nonneg.mpr c⟩,by simp⟩
    · rintro ⟨p,hp,q,⟨qw,qc⟩,rfl⟩
      exact ⟨p,hp,by change p.1+q.1≤p.1;exact add_le_of_nonpos_right qw,
        by change p.2≤p.2+q.2;exact le_add_of_nonneg_right qc⟩
  rw [eq]
  exact (isClosed_Iic.prod isClosed_Ici).add_left_of_isCompact h

noncomputable def center {A : Type} [Fintype A] [Nonempty A] (v : A→Point) : Point :=
  (Finset.univ.inf' univ_nonempty (fun a => (v a).1),Finset.univ.sup' univ_nonempty (fun a => (v a).2))

noncomputable def together {A : Type} [Fintype A] [Nonempty A] (K : A→Set Point) :=
  center '' (Set.pi Set.univ K)

theorem compact_together {A : Type} [Fintype A] [Nonempty A] {K : A→Set Point} (h : ∀a,IsCompact (K a)) :
    IsCompact (together K) := by
  apply (isCompact_univ_pi h).image
  apply Continuous.prodMk
  · exact Continuous.finset_inf'_apply univ_nonempty (fun a _ => continuous_fst.comp (continuous_apply a))
  · exact Continuous.finset_sup'_apply univ_nonempty (fun a _ => continuous_snd.comp (continuous_apply a))

theorem common {A : Type} [Fintype A] [Nonempty A] (K : A→Set Point) (p : Point) :
    p∈dom (together K) ↔ ∀a,p∈dom (K a) := by
  constructor
  · rintro ⟨_,⟨v,hv,rfl⟩,w,c⟩ a
    exact ⟨v a,hv a (Set.mem_univ _),w.trans (inf'_le _ (mem_univ a)),(le_sup' _ (mem_univ a)).trans c⟩
  · intro h
    choose v hv w c using h
    exact ⟨center v,⟨v,fun a _ => hv a,rfl⟩,le_inf' Finset.univ_nonempty _ (fun a _ => w a),sup'_le Finset.univ_nonempty _ (fun a _ => c a)⟩

def prob (r : ℝ) (b : Bool) : ℝ := if b then r else 1-r

noncomputable def term (p q : ℝ) := q*Real.log q - q*Real.log p

theorem term_eq {p : ℝ} (pos : 0<p) (q : ℝ) : term p q=q*Real.log (q/p) := by
  by_cases z : q=0
  · simp [term,z]
  · rw [term,Real.log_div z pos.ne'];ring

noncomputable def outcome (p : Bool→ℝ) (z : ℝ×(Bool→Point)) : Point :=
  (1+∑b,prob z.1 b*(z.2 b).1,∑b,(term (p b) (prob z.1 b)+prob z.1 b*(z.2 b).2))

noncomputable def next (p : Bool→ℝ) (K : Bool→Set Point) :=
  outcome p '' ((Set.Icc (0:ℝ) 1) ×ˢ Set.pi Set.univ K)

theorem compact_next (p : Bool→ℝ) {K : Bool→Set Point} (h : ∀b,IsCompact (K b)) :
    IsCompact (next p K) := by
  apply (isCompact_Icc.prod (isCompact_univ_pi h)).image
  have pr (b : Bool) : Continuous (fun z : ℝ×(Bool→Point) => prob z.1 b) := by cases b <;> simp [prob] <;> fun_prop
  have termc (b : Bool) : Continuous (fun z : ℝ×(Bool→Point) => term (p b) (prob z.1 b)) :=
    (Real.continuous_mul_log.comp (pr b)).sub ((pr b).mul continuous_const)
  unfold outcome
  fun_prop (disch := assumption)

variable {X Q Z : Type} [Fintype Q] [Fintype Z]
open Cert GridRecursion

theorem action (M : Model X Q Z) (pos : ∀x,0<M.mass x) {U : Finset X} (a : Action M U)
    (S : Finset X→Set Point) (K : Bool→Set Point) (rep : ∀b,S (child M U a.val b)=dom (K b)) :
    dom (next (nom M U a) K)=Forced M S U a := by
  have pp := (nominal M pos a).1
  ext z
  constructor
  · rintro ⟨_,⟨⟨r,v⟩,⟨hr,hv⟩,rfl⟩,w,c⟩
    have qp (b : Bool) : 0≤prob r b := by cases b <;> simp [prob,hr.1,hr.2]
    refine ⟨prob r,qp,by simp [Fintype.sum_bool,prob],v,fun b => ?_,w,?_⟩
    · rw [rep];exact ⟨v b,hv b (Set.mem_univ _),le_rfl,le_rfl⟩
    · simpa only [outcome,term_eq (pp _),mul_add] using c
  · rintro ⟨q,qp,qn,v,hv,w,c⟩
    have core (b : Bool) : ∃u∈K b,(v b).1≤u.1 ∧ u.2≤(v b).2 := by
      change v b∈dom (K b);rw [←rep];exact hv b
    choose u hu uw uc using core
    have qid (b : Bool) : prob (q true) b=q b := by
      cases b
      · simp only [Fintype.sum_bool] at qn;simp [prob];linarith
      · simp [prob]
    have qt : q true≤1 := by rw [←qn,Fintype.sum_bool];linarith [qp false]
    refine ⟨outcome _ (q true,u),⟨(q true,u),⟨⟨qp _,qt⟩,fun b _ => hu b⟩,rfl⟩,?_,?_⟩
    · simp only [outcome,qid]
      exact w.trans (add_le_add_right (sum_le_sum (fun b _ => mul_le_mul_of_nonneg_left (uw b) (qp b))) 1)
    · simp only [outcome,qid,term_eq (pp _)]
      refine le_trans (sum_le_sum (fun b _ => ?_)) c
      rw [mul_add];exact add_le_add_right (mul_le_mul_of_nonneg_left (uc b) (qp b)) _

#print axioms closed
#print axioms action
end QueryDiscount.EntropyCore
