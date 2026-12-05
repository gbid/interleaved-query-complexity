import QueryCertValue
namespace QueryDiscount.Cert
open Finset
open scoped BigOperators
variable {X Q Z I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype Q] [Fintype Z]
def join (S : Box X I) (T : Box X J) : Box X (I⊕J) := Sum.elim S T
theorem mass_join (M : Model X Q Z) (S : Box X I) (T : Box X J) : mass M (join S T)=mass M S*mass M T := by
  simp [mass,Fintype.prod_sum_type,join]
theorem good_join (M : Model X Q Z) (S : Box X I) (T : Box X J) : good M (join S T)↔good M S ∧ good M T := by
  constructor
  · intro h;exact ⟨fun i => h (.inl i),fun j => h (.inr j)⟩
  · rintro ⟨a,b⟩ (i|j)
    · exact a i
    · exact b j
theorem next_join_left (M : Model X Q Z) (S : Box X I) (T : Box X J) (i : I) (q : Q) (b : Bool) :
    next M (join S T) (.inl i,q) b=join (next M S (i,q) b) T := by
  funext j;cases j with
  | inl v => by_cases h : v=i <;> simp [next,join,h,Function.update]
  | inr v => simp [next,join,Function.update]
theorem next_join_right (M : Model X Q Z) (S : Box X I) (T : Box X J) (j : J) (q : Q) (b : Bool) :
    next M (join S T) (.inr j,q) b=join S (next M T (j,q) b) := by
  funext i;cases i with
  | inl v => simp [next,join,Function.update]
  | inr v => by_cases h : v=j <;> simp [next,join,h,Function.update]

theorem stop_left (M : Model X Q Z) (S : Box X I) (T : Box X J) :
    stop M S*mass M T≤stop M (join S T) := by
  classical
  by_cases a : good M S
  · simp [stop,a,good_join,mass_join];split <;> positivity [mass_pos M S,mass_pos M T]
  · simp [stop,a,good_join,mass_join]
theorem stop_right (M : Model X Q Z) (S : Box X I) (T : Box X J) :
    mass M S*stop M T≤stop M (join S T) := by
  classical
  by_cases b : good M T
  · simp [stop,b,good_join,mass_join];split <;> positivity [mass_pos M S,mass_pos M T]
  · simp [stop,b,good_join,mass_join]

theorem ignore_left (M : Model X Q Z) (k) (S : Box X I) (T : Box X J) :
    mass M S*value M k T≤value M k (join S T) := by
  induction k generalizing S T with
  | zero => exact stop_right M S T
  | succ k ih =>
    apply floor_value _ _ _
    · exact (mul_le_mul_of_nonneg_left (base M _ T) (mass_pos M S)).trans (stop_right M S T)
    · rintro ⟨i|j,q⟩
      · simp only [next_join_left]
        have v := add_le_add (ih (next M S (i,q) true) T) (ih (next M S (i,q) false) T)
        rw [←add_mul,mass_split] at v
        exact (mul_le_mul_of_nonneg_left (mono M k T) (mass_pos M S)).trans v
      · simp only [next_join_right]
        have v := add_le_add (ih S (next M T (j,q) true)) (ih S (next M T (j,q) false))
        rw [←mul_add] at v
        exact (mul_le_mul_of_nonneg_left (split M k T (j,q)) (mass_pos M S)).trans v

theorem ignore_right (M : Model X Q Z) (k) (S : Box X I) (T : Box X J) :
    value M k S*mass M T≤value M k (join S T) := by
  induction k generalizing S T with
  | zero => exact stop_left M S T
  | succ k ih =>
    apply floor_value _ _ _
    · exact (mul_le_mul_of_nonneg_right (base M _ S) (mass_pos M T)).trans (stop_left M S T)
    · rintro ⟨i|j,q⟩
      · simp only [next_join_left]
        have v := add_le_add (ih (next M S (i,q) true) T) (ih (next M S (i,q) false) T)
        rw [←add_mul] at v
        exact (mul_le_mul_of_nonneg_right (split M k S (i,q)) (mass_pos M T)).trans v
      · simp only [next_join_right]
        have v := add_le_add (ih S (next M T (j,q) true)) (ih S (next M T (j,q) false))
        rw [←mul_add,mass_split] at v
        exact (mul_le_mul_of_nonneg_right (mono M k S) (mass_pos M T)).trans v

theorem combined (M : Model X Q Z) (k l : ℕ) (S : Box X I) (T : Box X J) :
    value M k S*value M l T≤value M (k+l+1) (join S T) := by
  apply floor_value _ _ _
  · exact (mul_le_mul (base M k S) (bounds M l T).2 (bounds M l T).1 (stop_bounds M S).1).trans (stop_left M S T)
  · rintro ⟨i|j,q⟩
    · simp only [next_join_left]
      cases k with
      | zero =>
        simp only [zero_add]
        have v := add_le_add (ignore_left M l (next M S (i,q) true) T) (ignore_left M l (next M S (i,q) false) T)
        rw [←add_mul,mass_split] at v
        exact (mul_le_mul_of_nonneg_right (bounds M 0 S).2 (bounds M l T).1).trans v
      | succ k =>
        rw [Nat.succ_add]
        have v := add_le_add (combined M k l (next M S (i,q) true) T) (combined M k l (next M S (i,q) false) T)
        rw [←add_mul] at v
        exact (mul_le_mul_of_nonneg_right (split M _ S _) (bounds M l T).1).trans v
    · simp only [next_join_right]
      cases l with
      | zero =>
        simp only [add_zero]
        have v := add_le_add (ignore_right M k S (next M T (j,q) true)) (ignore_right M k S (next M T (j,q) false))
        rw [←mul_add,mass_split] at v
        exact (mul_le_mul_of_nonneg_left (bounds M 0 T).2 (bounds M k S).1).trans v
      | succ l =>
        have v := add_le_add (combined M k l S (next M T (j,q) true)) (combined M k l S (next M T (j,q) false))
        rw [←mul_add] at v
        exact (mul_le_mul_of_nonneg_left (split M _ T _) (bounds M k S).1).trans v
termination_by k+l
decreasing_by all_goals omega
#print axioms combined
end QueryDiscount.Cert
