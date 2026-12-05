import QueryCertTensor
import Mathlib.Analysis.Subadditive
namespace QueryDiscount.Cert
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Q] [Fintype Z]
theorem reindex (M : Model X Q Z) (e : I≃J) (k) (S : Box X J) : value M k (S∘e)≤value M k S := by
  have stop_eq (U : Box X J) : stop M (U∘e)=stop M U := by
    have hm : mass M (U∘e)=mass M U := Equiv.prod_comp e (fun j => localMass M (U j))
    have hg : good M (U∘e)↔good M U := ⟨fun h j => by simpa [Function.comp_def] using h (e.symm j),fun h i => h (e i)⟩
    by_cases h : good M U
    · simp [stop,h,hg.mpr h]
    · simp [stop,h,mt hg.mp h,hm]
  induction k generalizing S with
  | zero => exact (stop_eq S).le
  | succ k ih =>
    apply floor_value _ _ _
    · exact (base M _ _).trans_eq (stop_eq S)
    · rintro ⟨j,q⟩
      have conv (b : Bool) : next M (S∘e) (e.symm j,q) b=next M S (j,q) b∘e := by
        funext i;by_cases eq : i=e.symm j
        · subst i;simp [next,Function.comp_def]
        · have ne : e i≠j := fun h => eq (by rw [←h];simp)
          simp [next,Function.comp_def,eq,ne]
      have h := split M k (S∘e) (e.symm j,q)
      simp_rw [conv] at h;exact h.trans (add_le_add (ih _) (ih _))

variable [Fintype X]
noncomputable def C (M : Model X Q Z) (n b : ℕ) := value M b (fun _ : Fin n => (univ : Finset X))
noncomputable def curve (M : Model X Q Z) (t : ℝ) (n : ℕ) := C M n ⌊t*n⌋₊
theorem cross (M : Model X Q Z) (n m b c : ℕ) : C M n b*C M m c≤C M (n+m) (b+c+1) := by
  let S := fun _ : Fin n => (univ:Finset X)
  let T := fun _ : Fin m => (univ:Finset X)
  let U := fun _ : Fin (n+m) => (univ:Finset X)
  have f : join S T=U∘finSumFinEquiv := by funext i;cases i <;> rfl
  have h := combined M b c S T;rw [f] at h;exact h.trans (reindex M finSumFinEquiv _ U)

theorem curve_tensor (M : Model X Q Z) {t : ℝ} (tp : 0≤t) (n m : ℕ) :
    curve M t n*curve M t m≤curve M t (n+m) := by
  have floors : ⌊t*(n+m:ℕ)⌋₊≤⌊t*n⌋₊+⌊t*m⌋₊+1 := by
    apply Nat.le_of_lt_succ;rw [Nat.floor_lt (by positivity)]
    push_cast;linarith [Nat.lt_floor_add_one (t*n),Nat.lt_floor_add_one (t*m)]
  exact (cross M n m _ _).trans (antitone M _ floors)
theorem c_bounds (M : Model X Q Z) (norm : ∑x,M.mass x=1) (n b) :
    0≤C M n b ∧ C M n b≤1 := by simpa [C,mass,localMass,norm] using bounds M b (fun _ : Fin n => (univ:Finset X))
theorem c_zero (M : Model X Q Z) (b) : C M 0 b=0 := by
  have g : good M (fun _ : Fin 0 => (univ:Finset X)) := fun i => Fin.elim0 i
  exact le_antisymm (by simpa [C,stop,g] using base M b (fun _ : Fin 0 => (univ:Finset X))) (bounds M b _).1
theorem positive (M : Model X Q Z) {t : ℝ} (tp : 0≤t) (one : 0<curve M t 1) :
    ∀ n : ℕ,0<n → 0<curve M t n := by
  intro n np;induction n with
  | zero => omega
  | succ n ih =>
    by_cases empty : n=0
    · simpa [empty] using one
    · exact (mul_pos (ih (Nat.pos_of_ne_zero empty)) one).trans_le (curve_tensor M tp n 1)
noncomputable def rate (M : Model X Q Z) (t : ℝ) :=
  sInf ((fun n : ℕ => -Real.log (curve M t n)/n) '' Set.Ici 1)
theorem cert_limit (M : Model X Q Z) (norm : ∑x,M.mass x=1) {t : ℝ} (tp : 0≤t)
    (one : 0<curve M t 1) : Tendsto (fun n : ℕ => -Real.log (curve M t n)/n) atTop (𝓝 (rate M t)) := by
  let f (n : ℕ) := -Real.log (curve M t n)
  have pf := positive M tp one
  have sub : Subadditive f := by
    intro n m
    by_cases nz : n=0
    · subst n;simp [f,curve,c_zero]
    by_cases mz : m=0
    · subst m;simp [f,curve,c_zero]
    have p := pf n (Nat.pos_of_ne_zero nz)
    have q := pf m (Nat.pos_of_ne_zero mz)
    have le := Real.log_le_log (mul_pos p q) (curve_tensor M tp n m)
    rw [Real.log_mul p.ne' q.ne'] at le;dsimp [f];linarith
  have bd : BddBelow (Set.range fun n => f n/n) := by
    refine ⟨0,?_⟩;rintro u ⟨n,rfl⟩
    obtain ⟨p,q⟩ := c_bounds M norm n ⌊t*n⌋₊
    exact div_nonneg (neg_nonneg.mpr (Real.log_nonpos p q)) (Nat.cast_nonneg _)
  simpa [Subadditive.lim,rate,f] using sub.tendsto_lim bd
#print axioms cert_limit
end QueryDiscount.Cert
