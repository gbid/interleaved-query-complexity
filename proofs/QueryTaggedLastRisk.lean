import QueryTaggedLastScan
namespace QueryDiscount.Missing
open Finset
open scoped BigOperators
def rare {n} (x : Word n) := ∀i,(x i).1=false
instance {n} (x : Word n) : Decidable (rare x) := by unfold rare;infer_instance
def lone {n} (j : Fin n) (x : Word n) := (x j).1=true ∧ ∀i,i≠j → (x i).1=false
instance {n} (j : Fin n) (x : Word n) : Decidable (lone j x) := by unfold lone;infer_instance
theorem misses_iff {n} (j : Fin (n+1)) (x : Word (n+1)) : misses j x ↔ ∀i,i≠j → (x i).1=false := by
  have eq (z:X) : answer z≠none↔z.1=false := by obtain ⟨t,d⟩ := z;cases t <;> simp [answer]
  simp only [misses,rest,eq]
  constructor
  · intro h i ne;obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq ne;exact h k
  · exact fun h k => h _ (Fin.succAbove_ne j k)
theorem short_none (x:X) : (short none).output localTest x≠answer x ↔x.1=true := by
  obtain ⟨t,d⟩ := x;cases t <;> cases d <;> decide
theorem short_some (x:X) (v:Bool) : (short (some v)).output localTest x≠answer x ↔x.1=false ∧ v≠x.2 := by
  obtain ⟨t,d⟩ := x;cases t <;> cases d <;> cases v <;> decide
theorem b_loss {n} (j : Fin (n+1)) (x : Word (n+1)) :
    loss (plan j none) x=if lone j x then 1 else 0 := by
  simp only [loss_formula,misses_iff,short_none];simp [lone,and_comm]
theorem a_loss {n} (j : Fin (n+1)) (v:Bool) (x : Word (n+1)) :
    loss (plan j (some v)) x=if rare x ∧ v≠(x j).2 then 1 else 0 := by
  simp only [loss_formula,short_some,misses_iff];apply if_congr _ rfl rfl
  constructor
  · rintro ⟨h,a,e⟩;refine ⟨fun i => ?_,e⟩;by_cases b : i=j
    · simpa [b] using a
    · exact h i b
  · rintro ⟨a,e⟩;exact ⟨fun _ _ => a _,a _,e⟩
theorem a_pair {n} (j : Fin (n+1)) (x : Word (n+1)) :
    (∑v,loss (plan j (some v)) x)=(if rare x then (1:ℝ) else 0) := by
  rw [Fintype.sum_bool];simp only [a_loss];cases d : (x j).2 <;> by_cases r : rare x <;> simp [r,d]
theorem a_b {n} (j : Fin (n+1)) (x : Word (n+1)) :
    (∑v,loss (plan j (some v)) x)+(∑i,loss (plan i none) x)≤1 := by
  rw [a_pair];simp_rw [b_loss]
  by_cases someL : ∃i,lone i x
  · obtain ⟨i,hi⟩ := someL
    have r : ¬rare x := fun a => by have := a i;simp [hi.1] at this
    have single (v : Fin (n+1)) : lone v x↔v=i := by
      constructor
      · intro hv;by_contra ne;have := hi.2 v ne;simp [hv.1] at this
      · rintro rfl;exact hi
    simp [r,single]
  · have no : ∀i,¬lone i x := by simpa using someL
    simp [no];split <;> norm_num
theorem loss_eq {n} (T : Run n) (x : Word n) :
    loss T x=1-successAt (copies model (Fin n)) x T := by
  have valid : (copies model (Fin n)).valid x (T.output probe x)=true ↔ T.output probe x=fun i => answer (x i) := by
    simp [copies,model,funext_iff]
  change (if T.output probe x=_ then _ else _)=1-(if (copies model (Fin n)).valid x (T.output probe x) then _ else _)
  rw [if_congr valid rfl rfl];split <;> norm_num
theorem lower_worst (n : ℕ) :
    1/((n:ℝ)+3)≤Cert.err (copies model (Fin (n+1))) (2*n+1) := by
  classical
  let L := copies model (Fin (n+1))
  let D := (Fintype.card (Data (n+1)):ℝ)
  let H (T : Run (n+1)) := 2*∑u,loss T (plant u none)+∑j,∑u,loss T (plant u (some j))
  have pos : 0<D := Nat.cast_pos.mpr Fintype.card_pos
  suffices hi : sSup (guaranteedBudget L (2*n+1))≤1-1/((n:ℝ)+3) by
    unfold Cert.err;linarith
  apply csSup_le ⟨_,budget_nonempty _ _⟩
  rintro w ⟨A,cap,g⟩
  have bd := A.mono (fun _ => D) H (fun r hr => hard _ (fun x => lt_of_le_of_lt (cap r hr x) (by omega)))
  rw [A.mean_const] at bd
  have risk (x : Word (n+1)) : A.mean (fun T => loss T x)≤1-w := by
    simp_rw [loss_eq];simp [Lottery.mean,mul_sub,sum_sub_distrib,A.normalized] at g ⊢
    linarith [g x]
  have pull (f : Run (n+1)→Data (n+1)→ℝ) :
      A.mean (fun T => ∑u,f T u)=∑u,A.mean (fun T => f T u) := by unfold Lottery.mean;simp_rw [mul_sum];rw [sum_comm]
  have s (j : Option (Fin (n+1))) : A.mean (fun T => ∑u,loss T (plant u j))≤D*(1-w) := by
    rw [pull];simpa [D,mul_sub] using sum_le_sum (s:=univ) (fun u _ => risk (plant u j))
  have eq : A.mean H=2*A.mean (fun T => ∑u,loss T (plant u none))+∑j,A.mean (fun T => ∑u,loss T (plant u (some j))) := by
    unfold H Lottery.mean;simp_rw [mul_add,mul_sum];rw [sum_add_distrib]
    congr 1
    · apply sum_congr rfl;intro r _;apply sum_congr rfl;intro u _;ring
    · rw [sum_comm]
  rw [eq] at bd
  have l := sum_le_sum (s:=univ) (fun i _ => s (some i))
  have m : (∑j : Fin (n+1),A.mean (fun T => ∑u,loss T (plant u (some j))))≤((n:ℝ)+1)*(D*(1-w)) := by simpa using l
  have scale : D*1≤D*((n+3)*(1-w)) := by nlinarith [s none]
  have fin := le_of_mul_le_mul_left scale pos
  have res : 1/((n:ℝ)+3)≤1-w := (div_le_iff₀ (by positivity)).mpr (by linarith)
  linarith
theorem upper_worst (n : ℕ) :
    Cert.err (copies model (Fin (n+1))) (2*n+1)≤1/((n:ℝ)+3) := by
  classical
  let L := copies model (Fin (n+1))
  let R := Bool⊕Fin (n+1)
  let T (s:R) : Run (n+1) := Sum.elim (fun v => plan 0 (some v)) (fun j => plan j none) s
  let d := (n:ℝ)+3
  have dp : 0<d := by dsimp [d];positivity
  have card : (Fintype.card R:ℝ)=d := by simp [R,d,Fintype.card_sum];ring
  let A : Lottery (Pair (n+1)) (Fin (n+1)→Z) := ⟨R,univ,fun _ => 1/d,fun _ => by positivity,
    by simp [card,dp.ne'],T⟩
  have mem : 1-1/d∈guaranteedBudget L (2*n+1) := by
    refine ⟨A,fun r _ x => ?_,?_⟩
    · cases r with
      | inl v => exact plan_cap 0 (some v) x
      | inr j => exact plan_cap j none x
    · intro x
      have l : (∑r,loss (T r) x)≤1 := by simpa [T,Fintype.sum_sum_type,R] using a_b 0 x
      have sc : A.mean (successAt L x)=1-(1/d)*(∑r,loss (T r) x) := by
        have h (r:R) : successAt L x (T r)=1-loss (T r) x := by rw [loss_eq];ring
        simp [A,Lottery.mean,h,mul_sub,sum_sub_distrib,←mul_sum,card,dp.ne']
      rw [sc];linarith [mul_le_mul_of_nonneg_left l (by positivity : 0≤1/d)]
  exact sub_le_comm.mp (le_csSup (budget_ceiling L _) mem)
theorem worst (n : ℕ) : Cert.err (copies model (Fin (n+1))) (2*n+1)=1/((n:ℝ)+3) :=
  le_antisymm (upper_worst n) (lower_worst n)
#print axioms worst
end QueryDiscount.Missing
