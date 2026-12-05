import QueryGridSupport
import Mathlib.Topology.Sequences

namespace QueryDiscount.GridCompact
open Set Filter GridSupport
open scoped Topology

/-- An upper limit phrased without any implicit boundedness convention. -/
def Upper (v : ℕ→ℝ) (r : ℝ) : Prop := ∀z,r<z → ∀ᶠ n in atTop,v n<z

theorem upper_of_le {f g : ℕ→ℝ} {a : ℝ} (le : ∀ᶠ n in atTop,f n≤g n) (h : Upper g a) : Upper f a :=
  fun z hz => le.and (h z hz) |>.mono (fun _ ⟨cmp,lt⟩ => cmp.trans_lt lt)

theorem limit_le {f : ℕ→ℝ} {a c : ℝ} (h : Upper f c) (l : Tendsto f atTop (𝓝 a)) : a≤c := by
  by_contra! no
  have cmp := le_of_tendsto l ((h ((a+c)/2) (by linarith)).mono (fun _ he => he.le))
  linarith

theorem upper_comp {f : ℕ→ℝ} {a : ℝ} (h : Upper f a) {φ : ℕ→ℕ} (ht : Tendsto φ atTop atTop) :
    Upper (f ∘ φ) a := fun z hz => ht (h z hz)

/-- A bounded sequence of supporting lines that is asymptotically below every
action obstacle has all its limiting lines in the common feasible epigraph. -/
theorem recover {A : Type} (lines : ℕ→ℝ×ℝ) (compact : Set (ℝ×ℝ)) (hc : IsCompact compact)
    (bounded : ∀ᶠ n in atTop,lines n∈compact) (S : Set (ℝ×ℝ)) (F : A→ℝ→ℝ)
    (recognize : ∀p : ℝ×ℝ,(∀a x,0≤x → p.1*x-p.2≤F a x) → p∈S)
    (obstacles : ∀a x,0≤x → Upper (fun n => (lines n).1*price n x-(lines n).2) (F a x))
    {s value : ℝ} (sp : 0≤s) (cap : ∀p∈S,p.1*s-p.2≤value) :
    Upper (fun n => (lines n).1*price n s-(lines n).2) value := by
  intro z zv
  by_contra no
  have freq : ∃ᶠ n : ℕ in atTop,z≤(lines n).1*price n s-(lines n).2 := by exact frequently_atTop.mpr (by simpa using no)
  obtain ⟨θ,θt,high⟩ := subseq_forall_of_frequently (x:=id) (p:=fun n => z≤(lines n).1*price n s-(lines n).2) tendsto_id freq
  change Tendsto θ atTop atTop at θt
  have inSet : ∀ᶠ n in atTop,(lines ∘ θ) n∈compact := θt bounded
  obtain ⟨p,_,φ,φm,lim⟩ := hc.tendsto_subseq' (x:=lines ∘ θ) inSet.frequently
  let σ := θ ∘ φ
  have σt : Tendsto σ atTop atTop := θt.comp φm.tendsto_atTop
  have eval (x : ℝ) (xp : 0≤x) :
      Tendsto ((fun n => (lines n).1*price n x-(lines n).2) ∘ σ) atTop (𝓝 (p.1*x-p.2)) :=
    (((continuous_fst.tendsto p).comp lim).mul ((limit xp).comp σt)).sub ((continuous_snd.tendsto p).comp lim)
  have hp := recognize p (fun a x xp => limit_le (upper_comp (obstacles a x xp) σt) (eval x xp))
  have ge := ge_of_tendsto (eval s sp) (Eventually.of_forall (fun n => high (φ n)))
  linarith [cap p hp]

#print axioms recover
end QueryDiscount.GridCompact
