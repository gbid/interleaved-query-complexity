import QueryVarianceDecision
import QueryRiskMoment

namespace QueryDiscount.VariancePhysical
open Finset Cert GridRecursion EntropyActions EntropyUnfold RiskMoment VarianceClock VarianceDecision
open scoped BigOperators
variable {X Q Z : Type} [Fintype Q] [Fintype Z] (M : Model X Q Z)

def squared (U : Finset X) (T : Tree Q Z) := ∑x∈U,M.mass x*(T.depth M.test x:ℝ)^2

def Has (U : Finset X) (T : Tree Q Z) (m v : ℝ) :=
  expected M U T=localMass M U*m ∧ squared M U T=localMass M U*(m^2+v)

omit [Fintype Q] [Fintype Z] in
private theorem leafHas (U : Finset X) (z : Z) : Has M U (.leaf z) 0 0 := by
  simp [Has,expected,squared,Tree.depth]

private theorem splitHas (pos : ∀x,0<M.mass x) {U : Finset X} (a : Action M U) (Y N : Tree Q Z)
    {y z u v : ℝ} (yes : Has M (child M U a.val true) Y y u) (no : Has M (child M U a.val false) N z v) :
    Has M U (.ask a.val Y N) (1+avg (nom M U a true) y z)
      (fluct (nom M U a true) y z+avg (nom M U a true) u v) := by
  let m := localMass M U
  let l := localMass M (child M U a.val true)
  let r := localMass M (child M U a.val false)
  have nn : 0<m := positive_mass M pos a
  have total : l+r=m := mass_partition M U a.val
  have e : expected M U (.ask a.val Y N)=m+expected M (child M U a.val true) Y+expected M (child M U a.val false) N := by
    dsimp [m,expected,child,localMass]
    simp only [sum_filter,←sum_add_distrib]
    apply sum_congr rfl;intro x _
    cases h : M.test a.val x <;> simp [Tree.depth,h] <;> ring
  have s : squared M U (.ask a.val Y N)=m+2*(expected M (child M U a.val true) Y+expected M (child M U a.val false) N)
      +squared M (child M U a.val true) Y+squared M (child M U a.val false) N := by
    dsimp [m,expected,squared,child,localMass]
    simp only [sum_filter,←sum_add_distrib,mul_sum]
    apply sum_congr rfl;intro x _
    cases h : M.test a.val x <;> simp [Tree.depth,h] <;> ring
  have f : nom M U a true=l/m := rfl
  change _=m*_ ∧ _=m*_
  rw [e,s,yes.1,no.1,yes.2,no.2,f]
  change m+l*y+r*z=m*(1+avg (l/m) y z) ∧ m+2*(l*y+r*z)+l*(y^2+u)+r*(z^2+v)=_
  rw [show r=m-l by linarith]
  dsimp [avg,fluct]
  constructor <;> field_simp <;> ring

omit [Fintype Q] [Fintype Z] in
private theorem joinExact {U : Finset X} {q : Q} {Y N : Tree Q Z}
    (yes : Exact M (child M U q true) Y) (no : Exact M (child M U q false) N) :
    Exact M U (.ask q Y N) := by
  intro x hx
  cases h : M.test q x
  · simpa [Tree.output,h] using no x (mem_filter.mpr ⟨hx,h⟩)
  · simpa [Tree.output,h] using yes x (mem_filter.mpr ⟨hx,h⟩)

theorem realize (pos : ∀x,0<M.mass x) {U G m v} (h : Moments G m v) (rep : Represents M U G) :
    ∃T,Exact M U T ∧ Has M U T m v := by
  induction h generalizing U with
  | done =>
    cases rep with
    | leaf k => obtain ⟨z,hz⟩ := k;exact ⟨.leaf z,hz,leafHas M _ z⟩
  | @ask n p c j y z u v hy hn iy ino =>
    cases rep with
    | ask unresolved _ e _ kids =>
      obtain ⟨Y,ye,yd⟩ := iy (kids j true)
      obtain ⟨N,ne,nd⟩ := ino (kids j false)
      exact ⟨_,joinExact M ye ne,splitHas M pos (e j) Y N yd nd⟩

/-- Prune an arbitrary physical tree, including wasted tests at certified and
unchanged residuals. The replacement is exact and no input gets deeper. -/
theorem prune [Nonempty Z] (pos : ∀x,0<M.mass x) (T : Tree Q Z) {U G} (rep : Represents M U G)
    (ex : Exact M U T) :
    ∃T' m v,Exact M U T' ∧ Has M U T' m v ∧ Moments G m v ∧ ∀x∈U,T'.depth M.test x≤T.depth M.test x := by
  induction T generalizing U G with
  | leaf z =>
    cases rep with
    | leaf k => exact ⟨.leaf z,0,0,ex,leafHas M U z,.done,fun _ _ => le_rfl⟩
    | ask unresolved => exact False.elim (unresolved ⟨z,ex⟩)
  | ask a Y N iy ino =>
    cases rep with
    | leaf k =>
      obtain ⟨z,hz⟩ := k
      exact ⟨.leaf z,0,0,hz,leafHas M U z,.done,fun _ _ => Nat.zero_le _⟩
    | @ask U unresolved n e c kids =>
      classical
      let S (b : Bool) := child M U a b
      have good (b : Bool) : Exact M (S b) (if b then Y else N) := by
        intro x hx
        obtain ⟨hu,hy⟩ := mem_filter.mp hx
        have h := ex x hu
        cases b <;> simpa [Tree.output,hy] using h
      by_cases ok : ∀b,(S b).card<U.card
      · obtain ⟨j,hj⟩ := e.surjective (⟨a,ok⟩ : Action M U)
        have eq : (e j).val=a := congrArg Subtype.val hj
        have reps (b) : Represents M (S b) (c j b) := by simpa [S,eq] using kids j b
        obtain ⟨Y',y,u,ey,hy,wy,dy⟩ := iy (reps true) (by simpa using good true)
        obtain ⟨N',z,v,en,hn,wn,dn⟩ := ino (reps false) (by simpa using good false)
        have goalH := splitHas M pos (e j) Y' N' (by simpa [S,eq] using hy) (by simpa [S,eq] using hn)
        rw [eq] at goalH
        refine ⟨.ask a Y' N',_,_,joinExact M ey en,goalH,.ask j wy wn,?_⟩
        intro x hx
        cases h : M.test a x
        · simpa [Tree.depth,h] using dn x (mem_filter.mpr ⟨hx,h⟩)
        · simpa [Tree.depth,h] using dy x (mem_filter.mpr ⟨hx,h⟩)
      · push Not at ok
        obtain ⟨b,hb⟩ := ok
        have eq : S b=U := eq_of_subset_of_card_le (filter_subset ..) hb
        have rep' : Represents M (S b) (.node n (fun i => nom M U (e i)) c) := by
          rw [eq];exact Represents.ask unresolved n e c kids
        have answer x (hx : x∈U) : M.test a x=b := (mem_filter.mp (show x∈S b by rwa [eq])).2
        cases b
        · obtain ⟨T',m,v,ex',H,w,d⟩ := ino rep' (by simpa using good false)
          rw [eq] at ex' H d
          exact ⟨T',m,v,ex',H,w,fun x hx => by simpa [Tree.depth,answer x hx] using (d x hx).trans (Nat.le_succ _)⟩
        · obtain ⟨T',m,v,ex',H,w,d⟩ := iy rep' (by simpa using good true)
          rw [eq] at ex' H d
          exact ⟨T',m,v,ex',H,w,fun x hx => by simpa [Tree.depth,answer x hx] using (d x hx).trans (Nat.le_succ _)⟩

/-- The computed root moments are the actual minimum conditional mean and the
two attained variance extremes of mean-optimal exact physical trees. -/
theorem extrema [Nonempty Z] (pos : ∀x,0<M.mass x) {U G} (ne : U.Nonempty) (rep : Represents M U G) :
    (∃T,Exact M U T ∧ Has M U T (mean G) (lower (optimal G))) ∧
    (∃T,Exact M U T ∧ Has M U T (mean G) (upper (optimal G))) ∧
    ∀T m v,Exact M U T → Has M U T m v → mean G≤m ∧
      (m=mean G → lower (optimal G)≤v ∧ v≤upper (optimal G)) := by
  refine ⟨realize M pos (attained G).1 rep,realize M pos (attained G).2 rep,?_⟩
  intro T m v ex old
  obtain ⟨T',k,w,_,fresh,law,d⟩ := prune M pos T rep ex
  have mass : 0<localMass M U := by
    obtain ⟨x,hx⟩ := ne
    exact sum_pos' (fun y _ => M.nonneg y) ⟨x,hx,pos x⟩
  have one : expected M U T'≤expected M U T := sum_le_sum (fun x hx =>
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (d x hx)) (M.nonneg x))
  rw [old.1,fresh.1] at one
  have km := (mul_le_mul_iff_right₀ mass).mp one
  have nom := EntropyUnfold.nominal M pos rep
  have kk := minimal law nom
  refine ⟨kk.trans km,?_⟩
  intro optimalM
  have keq : k=mean G := le_antisymm (km.trans optimalM.le) kk
  have same : expected M U T'=expected M U T := by rw [fresh.1,old.1,keq,optimalM]
  have zero : ∑x∈U,(M.mass x*(T.depth M.test x:ℝ)-M.mass x*(T'.depth M.test x:ℝ))=0 := by
    rw [sum_sub_distrib];exact sub_eq_zero.mpr same.symm
  have depths (x : X) (hx : x∈U) : T'.depth M.test x=T.depth M.test x := by
    have each := (sum_eq_zero_iff_of_nonneg (fun y hy => sub_nonneg.mpr (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr (d y hy)) (M.nonneg y)))).mp zero x hx
    have eq := mul_left_cancel₀ (pos x).ne' (sub_eq_zero.mp each)
    exact_mod_cast eq.symm
  have sq : squared M U T'=squared M U T := sum_congr rfl (fun x hx => by rw [depths x hx])
  rw [fresh.2,old.2,optimalM,keq] at sq
  have eq := mul_left_cancel₀ mass.ne' sq
  have equal : w=v := by linarith
  rw [←equal]
  exact limits law nom keq

#print axioms extrema
#print axioms realize
#print axioms prune
end QueryDiscount.VariancePhysical
