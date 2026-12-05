import QueryCertLimit
namespace QueryDiscount.Cert
open Finset
open scoped BigOperators
variable {X Q Z I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Q] [Fintype Z]
theorem known_side (M : Model X Q Z) (S : Box X I) (g : good M S) (k) (T : Box X J) :
    value M k (join S T)≤mass M S*value M k T := by
  have terminal (U : Box X J) : stop M (join S U)=mass M S*stop M U := by
    classical
    by_cases h : good M U
    · simp [stop,h,(good_join M S U).mpr ⟨g,h⟩]
    · have h' : ¬good M (join S U) := fun v => h ((good_join M S U).mp v).2
      simp [stop,h,h',mass_join]
  induction k generalizing T with
  | zero => exact (terminal T).le
  | succ k ih =>
    rcases choice M k T with v|⟨⟨j,q⟩,v⟩
    · exact (base M _ _).trans_eq ((terminal T).trans (congrArg _ v.symm))
    · rw [v,mul_add]
      have h := split M k (join S T) (.inr j,q);simp only [next_join_right] at h
      exact h.trans (add_le_add (ih _) (ih _))

theorem stop_first (M : Model X Q Z) (S : Box X I) (l k) (T : Box X J) :
    value M (k+l) (join S T)≤stop M S*mass M T+mass M S*value M l T := by
  classical
  by_cases g : good M S
  · rw [stop,if_pos g,zero_mul,zero_add]
    exact (antitone M _ (Nat.le_add_left _ _)).trans (known_side M S g l T)
  · rw [stop,if_neg g]
    have b := (bounds M (k+l) (join S T)).2;rw [mass_join] at b
    exact b.trans (le_add_of_nonneg_right (mul_nonneg (mass_pos M S) (bounds M l T).1))
theorem schedule (M : Model X Q Z) (b c : ℕ) (S : Box X I) (T : Box X J) :
    value M (b+c) (join S T)≤value M b S*mass M T+mass M S*value M c T := by
  induction b generalizing S with
  | zero => exact stop_first M S c 0 T
  | succ b ih =>
    rcases choice M b S with v|⟨⟨i,q⟩,v⟩
    · rw [v];exact stop_first M S c _ T
    · rw [Nat.succ_add]
      have a := split M (b+c) (join S T) (.inl i,q)
      simp only [next_join_left] at a
      have h := a.trans (add_le_add (ih (next M S (i,q) true)) (ih (next M S (i,q) false)))
      rw [v,←mass_split M S (i,q)]
      linarith

variable [Fintype X]
theorem root_schedule (M : Model X Q Z) (norm : ∑x,M.mass x=1) (n k b c : ℕ) :
    C M (n+k) (b+c)≤C M n b+C M k c := by
  let S := fun _ : Fin n => (univ:Finset X)
  let T := fun _ : Fin k => (univ:Finset X)
  let U := fun _ : Fin (n+k) => (univ:Finset X)
  have f : join S T=U∘finSumFinEquiv := by funext i;cases i <;> rfl
  have h := reindex M (finSumFinEquiv (m:=n) (n:=k)).symm (b+c) (join S T)
  rw [f] at h
  have id' : (U∘finSumFinEquiv)∘(finSumFinEquiv (m:=n) (n:=k)).symm=U := by funext i;rfl
  rw [id',←f] at h
  have u := h.trans (schedule M b c S T)
  simpa [C,S,T,U,mass,localMass,norm] using u
theorem curve_schedule (M : Model X Q Z) (norm : ∑x,M.mass x=1) {t : ℝ} (tp : 0≤t) (n k : ℕ) :
    curve M t (n+k)≤curve M t n+curve M t k := by
  have floors : ⌊t*n⌋₊+⌊t*k⌋₊≤⌊t*(n+k:ℕ)⌋₊ := by
    apply Nat.le_floor;push_cast;linarith [Nat.floor_le (by positivity : 0≤t*n),Nat.floor_le (by positivity : 0≤t*k)]
  exact (antitone M _ floors).trans (root_schedule M norm n k _ _)
theorem zero_all (M : Model X Q Z) (norm : ∑x,M.mass x=1) {t : ℝ} (tp : 0≤t) (zero : curve M t 1=0) :
    ∀n,curve M t n=0 := by
  intro n;induction n with
  | zero => exact c_zero _ _
  | succ n ih =>
    apply le_antisymm _ (c_bounds M norm _ _).1
    change curve M t (n+1)≤0
    have h := curve_schedule M norm tp n 1;simpa only [ih,zero,add_zero] using h
#print axioms zero_all
end QueryDiscount.Cert
