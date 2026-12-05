import QueryWorstLimit

namespace QueryDiscount
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type}

def readAll : List Q → (List Bool → Z) → Tree Q Z
  | [],f => .leaf (f [])
  | q::qs,f => .ask q (readAll qs (fun bs => f (true::bs))) (readAll qs (fun bs => f (false::bs)))

theorem read_all_output (test : Q → X → Bool) (qs : List Q) (f : List Bool → Z) (x : X) :
    (readAll qs f).output test x = f (qs.map (fun q => test q x)) := by
  induction qs generalizing f with
  | nil => rfl
  | cons q qs ih => cases h : test q x <;> simp [readAll,Tree.output,h,ih]

variable [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

theorem soluble_of_separates (M : Model X Q Z)
    (sep : ∀ x y : X,x ≠ y → ∃ q,M.test q x ≠ M.test q y)
    (total : ∀ x,∃ z,M.valid x z = true) : ∃ T,globalExact M T := by
  classical
  let qs := (univ:Finset Q).toList
  let record (x : X) := qs.map (fun q => M.test q x)
  have inj : Function.Injective record := by
    intro x y he;by_contra ne
    obtain ⟨q,h⟩ := sep x y ne
    exact h (List.map_inj_left.mp he q (by simp [qs]))
  let answer (x : X) := Classical.choose (total x)
  let f (bs : List Bool) := answer (Function.invFun record bs)
  refine ⟨readAll qs f,?_⟩
  intro x;rw [read_all_output]
  change M.valid x (answer (Function.invFun record (record x))) = true
  rw [Function.leftInverse_invFun inj]
  exact Classical.choose_spec (total x)

open Classical in
noncomputable def supportOf (M : Model X Q Z) := (univ:Finset X).filter (fun x => 0<M.mass x)

noncomputable def exactCost (M : Model X Q Z) (U : Finset X) : ℝ :=
  sInf {c | ∃ T : Tree Q Z, exactOn M U T ∧ expected M U T = c}

theorem three_limits (M : Model X Q Z) (norm : ∑ x,M.mass x = 1)
    (sep : ∀ x y : X,x ≠ y → ∃ q,M.test q x ≠ M.test q y)
    (total : ∀ x,∃ z,M.valid x z = true) {ε : ℝ} (ep : 0<ε) (el : ε<1) :
    let U := supportOf M
    Tendsto (fun n : ℕ => (sInf (feasibleDepth M U ε n) : ℕ)/(n:ℝ)) atTop (𝓝 (exactCost M U)) ∧
    Tendsto (fun n : ℕ => sInf (feasibleExpected M U ε n)/(n:ℝ)) atTop (𝓝 ((1-ε)*exactCost M U)) ∧
    Tendsto (fun n : ℕ => (sInf (feasibleRandom M ε n) : ℕ)/(n:ℝ)) atTop (𝓝 (sInf (lasVegasBudgets M))) := by
  classical
  intro U
  have nrm : ∑ x ∈ U,M.mass x = 1 := by
    rw [←norm]
    apply sum_subset (subset_univ _)
    intro x _ no
    have ne : ¬0<M.mass x := fun p => no (mem_filter.mpr ⟨mem_univ _,p⟩)
    exact le_antisymm (le_of_not_gt ne) (M.nonneg x)
  obtain ⟨T,ht⟩ := soluble_of_separates M sep total
  obtain ⟨A,good,opt⟩ := attained_exact M U ⟨T,fun x _ _ => ht x⟩
  have eq : exactCost M U = expected M U A := by
    unfold exactCost
    have mem : expected M U A ∈ {c | ∃ T : Tree Q Z, exactOn M U T ∧ expected M U T = c} :=
      ⟨A,good,rfl⟩
    have below (c : ℝ) (hc : ∃ T : Tree Q Z, exactOn M U T ∧ expected M U T = c) : expected M U A ≤ c := by
      obtain ⟨T,gt,rfl⟩ := hc;exact opt T gt
    exact le_antisymm (csInf_le ⟨_,below⟩ mem) (le_csInf ⟨_,mem⟩ below)
  rw [eq]
  exact ⟨distributional_depth_limit M U nrm ep el A good opt,
    distributional_expected_limit M U nrm ep.le el A good opt,randomized_depth_limit M ⟨T,ht⟩ ep el⟩

#print axioms three_limits
end QueryDiscount
