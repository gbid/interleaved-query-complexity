import QueryVarianceClock
import QueryEntropyUnfold

namespace QueryDiscount.VarianceDecision
open Finset VarianceClock
open scoped BigOperators
abbrev E := EntropyTree.Game
abbrev V := VarianceClock.Game

noncomputable def best {n : ℕ} (f : Fin (n+1)→ℝ) := univ.inf' univ_nonempty f
private theorem attains {n : ℕ} (f : Fin (n+1)→ℝ) : ∃j,f j=best f := by
  obtain ⟨j,_,e⟩ := univ.exists_mem_eq_inf' univ_nonempty f
  exact ⟨j,e.symm⟩

open Classical in
noncomputable def select {n : ℕ} (f : Fin (n+1)→ℝ) (i : Fin (n+1)) :=
  if f i=best f then i else Classical.choose (attains f)

theorem selected {n : ℕ} (f : Fin (n+1)→ℝ) (i : Fin (n+1)) : f (select f i)=best f := by
  classical
  by_cases e : f i=best f
  · simp [select,e]
  · simp [select,e,Classical.choose_spec (attains f)]

noncomputable def mean : E → ℝ
  | .done => 0
  | .node _ p c => best (fun j => 1+avg (p j true) (mean (c j true)) (mean (c j false)))

def fluct (p y n : ℝ) := p*(1-p)*(y-n)^2

/-- Retract all actions onto the minimizing actions; repeated actions have
no effect on a minimum, maximum, or history-wise feasibility. -/
noncomputable def optimal : E → V
  | .done => .leaf
  | .node n p c =>
    let f j := 1+avg (p j true) (mean (c j true)) (mean (c j false))
    let i := select f
    .node n (fun j => p (i j) true)
      (fun j => fluct (p (i j) true) (mean (c (i j) true)) (mean (c (i j) false)))
      (fun j b => optimal (c (i j) b))

private theorem prob {G : E} (h : EntropyTree.Nominal G) {n p c} (eq : G=.node n p c) (j) :
    0<p j true ∧ p j true<1 := by
  subst G
  have bound := (h j).2.1
  simp at bound
  exact ⟨(h j).1 true,by linarith [(h j).1 false]⟩

theorem regularOptimal (G : E) (nom : EntropyTree.Nominal G) : regular (optimal G) := by
  induction G with
  | done => trivial
  | node n p c ih =>
    let f j := 1+avg (p j true) (mean (c j true)) (mean (c j false))
    let i := select f
    constructor
    · intro j
      obtain ⟨lo,hi⟩ := prob nom rfl (i j)
      exact ⟨lo.le,hi.le,mul_nonneg (mul_nonneg lo.le (sub_nonneg.mpr hi.le)) (sq_nonneg _)⟩
    · exact fun j b => ih (i j) b ((nom (i j)).2.2 b)

/-- Joint mean and variance of a complete informative exact one-row policy. -/
inductive Moments : E → ℝ → ℝ → Prop where
  | done : Moments .done 0 0
  | ask {n : ℕ} {p : Fin (n+1)→Bool→ℝ} {c : Fin (n+1)→Bool→E} (j : Fin (n+1))
      {y z u v : ℝ} (yes : Moments (c j true) y u) (no : Moments (c j false) z v) :
      Moments (.node n p c) (1+avg (p j true) y z) (fluct (p j true) y z+avg (p j true) u v)

private theorem monotoneAvg {p v w V W : ℝ} (hp : 0≤p) (hq : p≤1) (a : v≤V) (b : w≤W) :
    avg p v w≤avg p V W := add_le_add (mul_le_mul_of_nonneg_left a hp)
      (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr hq))

theorem minimal {G : E} {m v : ℝ} (h : Moments G m v) (nom : EntropyTree.Nominal G) : mean G≤m := by
  induction h with
  | done => rfl
  | @ask n p c j y z u v yes no iy ino =>
    have bounds := prob nom rfl j
    have le := monotoneAvg bounds.1.le bounds.2.le (iy ((nom j).2.2 true)) (ino ((nom j).2.2 false))
    exact (inf'_le (s:=univ) (fun k => 1+avg (p k true) (mean (c k true)) (mean (c k false))) (mem_univ j)).trans (by linarith)

theorem limits {G : E} {m v : ℝ} (h : Moments G m v) (nom : EntropyTree.Nominal G) (eq : m=mean G) :
    lower (optimal G)≤v ∧ v≤upper (optimal G) := by
  induction h with
  | done => exact ⟨le_rfl,le_rfl⟩
  | @ask n p c j y z u v yes no iy ino =>
    let f k := 1+avg (p k true) (mean (c k true)) (mean (c k false))
    have bounds := prob nom rfl j
    have ym := minimal yes ((nom j).2.2 true)
    have zm := minimal no ((nom j).2.2 false)
    have bj : best f≤f j := inf'_le (s:=univ) f (mem_univ j)
    change 1+avg (p j true) y z=best f at eq
    have e : f j=best f := by
      have hh := monotoneAvg bounds.1.le bounds.2.le ym zm
      dsimp [f] at bj ⊢
      linarith
    have ym' : y=mean (c j true) := by
      dsimp [f,avg] at e eq
      by_contra! diff
      nlinarith [mul_pos bounds.1 (lt_of_le_of_ne ym (Ne.symm diff) |> sub_pos.mpr),
        mul_nonneg (sub_nonneg.mpr bounds.2.le) (sub_nonneg.mpr zm)]
    have zm' : z=mean (c j false) := by
      dsimp [f,avg] at e eq
      by_contra! diff
      nlinarith [mul_pos (sub_pos.mpr bounds.2) (lt_of_le_of_ne zm (Ne.symm diff) |> sub_pos.mpr),
        mul_nonneg bounds.1.le (sub_nonneg.mpr ym)]
    have fixed : select f j=j := by simp [select,e]
    obtain ⟨ly,uy⟩ := iy ((nom j).2.2 true) ym'
    obtain ⟨ln,un⟩ := ino ((nom j).2.2 false) zm'
    have low := inf'_le (s:=univ) (fun k => fluct (p (select f k) true) (mean (c (select f k) true)) (mean (c (select f k) false))+
      avg (p (select f k) true) (lower (optimal (c (select f k) true))) (lower (optimal (c (select f k) false)))) (mem_univ j)
    have high := le_sup' (s:=univ) (fun k => fluct (p (select f k) true) (mean (c (select f k) true)) (mean (c (select f k) false))+
      avg (p (select f k) true) (upper (optimal (c (select f k) true))) (upper (optimal (c (select f k) false)))) (mem_univ j)
    rw [fixed] at low high
    rw [ym',zm']
    exact ⟨low.trans (add_le_add_right (monotoneAvg bounds.1.le bounds.2.le ly ln) _),
      (add_le_add_right (monotoneAvg bounds.1.le bounds.2.le uy un) _).trans high⟩

theorem attained (G : E) : Moments G (mean G) (lower (optimal G)) ∧ Moments G (mean G) (upper (optimal G)) := by
  induction G with
  | done => exact ⟨.done,.done⟩
  | node n p c ih =>
    let f k := 1+avg (p k true) (mean (c k true)) (mean (c k false))
    let i := select f
    let extreme (op : V→ℝ) k := fluct (p (i k) true) (mean (c (i k) true)) (mean (c (i k) false))+
      avg (p (i k) true) (op (optimal (c (i k) true))) (op (optimal (c (i k) false)))
    obtain ⟨j,_,jmin⟩ := univ.exists_mem_eq_inf' univ_nonempty (extreme lower)
    obtain ⟨k,_,kmax⟩ := univ.exists_mem_eq_sup' univ_nonempty (extreme upper)
    constructor
    · change Moments _ (best f) (univ.inf' univ_nonempty (extreme lower))
      rw [jmin,←selected f j]
      exact .ask (i j) (ih (i j) true).1 (ih (i j) false).1
    · change Moments _ (best f) (univ.sup' univ_nonempty (extreme upper))
      rw [kmax,←selected f k]
      exact .ask (i k) (ih (i k) true).2 (ih (i k) false).2

theorem fromTable {X Q Z : Type} [Fintype Q] [Fintype Z] (M : Model X Q Z)
    (pos : ∀x,0<M.mass x) (exh : ∀U,¬Cert.known M U → Nonempty (GridRecursion.Action M U)) (U : Finset X) :
    ∃G,EntropyUnfold.Represents M U G ∧ ∀ (_ : 0<lower (optimal G)),
      fits (lower (optimal G)) (upper (optimal G)) (optimal G) 1 ↔
      checked (lower (optimal G)) (upper (optimal G)) (optimal G) := by
  obtain ⟨G,rep⟩ := EntropyUnfold.construct M exh U
  have nom := EntropyUnfold.nominal M pos rep
  exact ⟨G,rep,fun hp => certificate _ (regularOptimal G nom) hp (limits (attained G).1 nom rfl).2⟩

#print axioms minimal
#print axioms limits
#print axioms attained
#print axioms fromTable
end QueryDiscount.VarianceDecision
