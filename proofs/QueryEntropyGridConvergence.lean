import QueryEntropyDual
import QueryEntropyProgram

namespace QueryDiscount.EntropyGridConvergence
open Finset Filter Cert GridSupport GridGeometry GridRecursion GridCompact GridLines GridObstacles EntropyActions EntropyRaw
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype Q] [Fintype Z]

theorem lower (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    {h : ℝ} (hn : 0≤h) (N : ℕ) (U : Finset X) : ∀j≤N,support M U (h*j)≤profile M h N U j := by
  induction U using (measure (fun U : Finset X => U.card)).wf.induction with
  | h U ih =>
    classical
    let D := regions M pos exh
    intro j jn
    by_cases done : known M U
    · have low := D.terminal U done (h*j) (mul_nonneg hn (Nat.cast_nonneg _))
      change support M U _=0 at low;rw [low];exact profile_nonneg M pos hn _ _ _
    · let _ := exh U done
      let f (k : ℕ) := Finset.univ.inf' (Finset.univ_nonempty (α:=Action M U))
        (target M h U (fun V _ => profile M h N V) k)
      have eq : profile M h N U=GridMinorant.hull N f := by
        rw [profile_eq];simp [step,done,show Nonempty (Action M U) from inferInstance,f]
      rw [eq];apply GridMinorant.maximal (j:=j) (v:=fun k => support M U (h*k)) _ jn
      constructor
      · intro k kn
        let s := h*k
        have sp : 0≤s := mul_nonneg hn (Nat.cast_nonneg _)
        obtain ⟨p,hp,val⟩ := (supports M pos exh U s sp).2
        apply le_inf' _ _
        intro a _
        have up := EntropyDual.forced_bound M pos exh U a ((live M pos done _).mp hp a) s sp
        have bound := GridObstacles.mono M pos a (fun b => ih _ (a.property b) k kn)
        change moment M U a (fun b => support M (child M U a.val b) s) ≤ _ at bound
        change p.1*s-p.2≤s+moment M U a (fun b => support M (child M U a.val b) s) at up
        change support M U s ≤ s+moment M U a (fun b => profile M h N (child M U a.val b) k)
        linarith
      · intro k kp _
        obtain ⟨p,hp,atp⟩ := (supports M pos exh U (h*k) (mul_nonneg hn (Nat.cast_nonneg _))).2
        have l := (supports M pos exh U (h*(k-1:ℕ)) (mul_nonneg hn (Nat.cast_nonneg _))).1 p hp
        have r := (supports M pos exh U (h*(k+1:ℕ)) (mul_nonneg hn (Nat.cast_nonneg _))).1 p hp
        have eq : ((k-1:ℕ):ℝ)=(k:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤k)];norm_num
        push_cast at r
        change 2*support M U (h*(k:ℝ))≤support M U (h*(k-1:ℕ))+support M U (h*(k+1:ℕ))
        rw [eq];push_cast
        rw [eq] at l
        nlinarith

theorem limit (M : Model X Q Z) (pos : ∀x,0<M.mass x) (exh : ∀U,¬known M U → Nonempty (Action M U))
    (U : Finset X) (s : ℝ) (sp : 0≤s) :
    Tendsto (fun n => sample M U n s) atTop (𝓝 (support M U s)) := by
  have up := EntropyGridLimit.upper M pos exh (regions M pos exh) U s sp
  obtain ⟨p,hp,val⟩ := (supports M pos exh U s sp).2
  have reach := ((GridSupport.limit sp).const_mul p.1).sub_const p.2
  rw [val] at reach
  apply tendsto_order.mpr
  refine ⟨?_,up⟩
  intro x xl
  filter_upwards [reach.eventually_const_lt xl,inside sp] with n near i
  have nn : 0≤1/(n:ℝ) := by positivity
  have posPrice : 0≤price n s := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have contact := (supports M pos exh U _ posPrice).1 p hp
  have low := lower M pos exh nn (n*n) U (index n s) i.le
  change x<p.1*price n s-p.2 at near
  exact near.trans_le (contact.trans (by simpa only [price,div_eq_inv_mul,one_div,sample,mul_one] using low))

#print axioms lower
#print axioms limit
end QueryDiscount.EntropyGridConvergence
