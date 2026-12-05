import QueryTaggedMissing
namespace QueryDiscount.Missing
open Finset
open scoped BigOperators
def dataProbe : Tree Bool Z := .ask false (.leaf (some true)) (.leaf (some false))
def exactScan : Tree Bool Z := .ask true (.leaf none) dataProbe
def short (a : Option Bool) : Tree Bool Z :=
  match a with
  | none => dataProbe
  | some v => .ask true (.leaf none) (.leaf (some v))
theorem out_exact (x : X) : exactScan.output localTest x=answer x := by
  obtain ⟨t,d⟩ := x;cases t <;> cases d <;> rfl
theorem cost_exact (x : X) : exactScan.depth localTest x=if x.1 then 1 else 2 := by
  obtain ⟨t,d⟩ := x;cases t <;> cases d <;> rfl
theorem cost_short (a) (x : X) : (short a).depth localTest x=1 := by
  obtain ⟨t,d⟩ := x;cases a <;> cases t <;> cases d <;> rfl
def rest {n} (j : Fin (n+1)) (x : Word (n+1)) : Fin n→Z := fun i => answer (x (j.succAbove i))
def lastTree {n} (a : Option Bool) (v : Fin n→Z) : Tree Bool Z :=
  if ∃i,v i=none then exactScan else short a
def plan {n} (j : Fin (n+1)) (a : Option Bool) : Run (n+1) :=
  (separate n (fun _ => exactScan)).substitute (fun p => (j.succAbove p.1,p.2)) (fun v =>
    (lastTree a v).substitute (fun q => (j,q)) (fun z => .leaf (j.insertNth z v)))
theorem plan_output {n} (j : Fin (n+1)) (a) (x : Word (n+1)) :
    (plan j a).output probe x=j.insertNth ((lastTree a (rest j x)).output localTest (x j)) (rest j x) := by
  unfold plan
  rw [substitute_output _ _ _ (copies model (Fin n)).test probe (x∘j.succAbove) x (fun _ => rfl),separate_output]
  change ((lastTree a (fun i => exactScan.output localTest (x (j.succAbove i)))).substitute _ _).output _ _=_
  simp_rw [out_exact]
  rw [substitute_output _ _ _ localTest probe (x j) x (fun _ => rfl)];simp only [Tree.output];congr 1;funext i;exact out_exact _
theorem plan_depth {n} (j : Fin (n+1)) (a) (x : Word (n+1)) :
    (plan j a).depth probe x=(∑i,exactScan.depth localTest (x (j.succAbove i)))+
      (lastTree a (rest j x)).depth localTest (x j) := by
  unfold plan
  rw [substitute_depth _ _ _ (copies model (Fin n)).test probe (x∘j.succAbove) x (fun _ => rfl),separate_output,separate_depth]
  change (∑i,exactScan.depth localTest (x (j.succAbove i)))+((lastTree a (fun i => exactScan.output localTest (x (j.succAbove i)))).substitute _ _).depth _ _=_
  simp_rw [out_exact]
  rw [substitute_depth _ _ _ localTest probe (x j) x (fun _ => rfl)];rfl
theorem plan_cap {n} (j : Fin (n+1)) (a) (x : Word (n+1)) : (plan j a).depth probe x≤2*n+1 := by
  rw [plan_depth];simp_rw [cost_exact];unfold lastTree
  have two : (∑_ : Fin n,2)=2*n := by simp [Nat.mul_comm]
  have bd (i : Fin n) : (if (x (j.succAbove i)).1 then 1 else 2)≤2 := by split <;> decide
  split
  · rename_i h;obtain ⟨i,hi⟩ := h
    have common : (x (j.succAbove i)).1=true := by
      change (if (x (j.succAbove i)).1 then none else some (x (j.succAbove i)).2)=none at hi
      split at hi <;> simp_all
    have strict := sum_lt_sum (s:=univ) (fun k _ => bd k) (show ∃k∈(univ : Finset (Fin n)),(if (x (j.succAbove k)).1 then 1 else 2)<2 from ⟨i,mem_univ _,by simp [common]⟩)
    rw [two] at strict;rw [cost_exact];split <;> omega
  · rw [cost_short];have h := sum_le_sum (s:=univ) (fun k _ => bd k);rw [two] at h;omega
def misses {n} (j : Fin (n+1)) (x : Word (n+1)) := ∀i,rest j x i≠none
instance {n} (j : Fin (n+1)) (x : Word (n+1)) : Decidable (misses j x) := by unfold misses;infer_instance
theorem loss_formula {n} (j : Fin (n+1)) (a) (x : Word (n+1)) :
    loss (plan j a) x=if misses j x ∧ (short a).output localTest (x j)≠answer (x j) then 1 else 0 := by
  have eq (z:Z) : j.insertNth z (rest j x)=(fun i => answer (x i)) ↔ z=answer (x j) := by
    rw [Fin.insertNth_eq_iff];exact ⟨And.left,fun h => ⟨h,rfl⟩⟩
  unfold loss;rw [plan_output,if_congr (eq _) rfl rfl];unfold lastTree
  by_cases h : misses j x
  · have no : ¬∃i,rest j x i=none := by push_neg;exact h
    simp [h,no]
  · have yes : ∃i,rest j x i=none := by simpa [misses] using h
    simp [h,yes,out_exact]
#print axioms plan_cap
#print axioms loss_formula
end QueryDiscount.Missing
