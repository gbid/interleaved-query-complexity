import QueryPlantScan
namespace QueryDiscount.Plant
open Finset
open scoped BigOperators
def unpack (r : R) : Bool×(Bool→Bool) := (r.val.testBit 0,fun j => if j then r.val.testBit 2 else r.val.testBit 1)
noncomputable def packing : R≃Bool×(Bool→Bool) :=
  Equiv.ofBijective unpack ⟨by decide,by decide⟩
noncomputable def decompose (n : ℕ) : (Fin n→R)≃(Fin n→Bool)×Cube (J n) where
  toFun s := (fun i => (packing (s i)).1,fun j => (packing (s j.1)).2 j.2)
  invFun v := fun i => packing.symm (v.1 i,fun j => v.2 (i,j))
  left_inv r := by funext i;exact packing.symm_apply_apply _
  right_inv v := by
    rcases v with ⟨a,b⟩
    apply Prod.ext
    · funext i;simp
    · funext j;simp
theorem template_charge (n : ℕ) (s : Fin n→R) :
    (∑i,template (s i))=charge ((decompose n s).2) := by
  unfold charge;rw [Fintype.sum_prod_type];apply sum_congr rfl;intro i _
  rw [Fintype.sum_bool];change template (s i)=(1+((unpack (s i)).2 true).toNat)+(1+((unpack (s i)).2 false).toNat)
  simp [unpack,template];omega
noncomputable def fair {D : Type} [Fintype D] (g : D→ℝ) := (∑i,g i)/(Fintype.card D:ℝ)
theorem fair_equiv {D E : Type} [Fintype D] [Fintype E] (e : D≃E) (g : E→ℝ) :
    fair (fun i => g (e i))=fair g := by simp [fair,e.sum_comp,Fintype.card_congr e]
theorem fair_snd {D E : Type} [Fintype D] [Nonempty D] [Fintype E] (g : E→ℝ) :
    fair (fun i : D×E => g i.2)=fair g := by
  unfold fair;rw [Fintype.sum_prod_type];simp [Fintype.card_prod,mul_div_mul_left _ _ (by exact_mod_cast Fintype.card_ne_zero : (Fintype.card D:ℝ)≠0)]
theorem template_tail (n b : ℕ) :
    fair (fun s : Fin n→R => if b<∑i,template (s i) then (1:ℝ) else 0)=tail n b := by
  simp_rw [template_charge]
  exact (fair_equiv (decompose n) (fun u => if b<charge u.2 then (1:ℝ) else 0)).trans (fair_snd (D:=Fin n→Bool) (fun u : Cube (J n) => if b<charge u then (1:ℝ) else 0))
def program {n} (s : Fin n→R) (b : ℕ) :=
  (separate n (fun i => order (s i))).cut (fun _ => false) b
theorem exec_good {n} (s : Fin n→R) (x : Fin n→X) (b) (fits : (∑i,(order (s i)).depth test (x i))≤b) :
    successAt (copies model (Fin n)) x (program s b)=1 := by
  let L := copies model (Fin n)
  have bd : (separate n (fun i => order (s i))).depth L.test x≤b := by
    rw [show (separate n (fun i => order (s i))).depth L.test x=_ from separate_depth model n _ x];exact fits
  have eq := cut_output L.test (fun _ => false) b _ x bd
  rw [show (separate n (fun i => order (s i))).output L.test x=_ from separate_output model n _ x] at eq
  have val : L.valid x ((program s b).output L.test x)=true := by
    rw [show (program s b).output L.test x=_ from eq];simp [L,copies,model,order_valid,test]
  simp [successAt,val,L] at *
theorem plant_upper (n b : ℕ) : Cert.err (copies model (Fin n)) b≤tail n b := by
  classical
  let L := copies model (Fin n)
  let d : ℝ := Fintype.card (Fin n→R)
  have dp : 0<d := by dsimp [d];positivity
  let A : Lottery (P n) (Fin n→Bool) := ⟨Fin n→R,univ,fun _ => d⁻¹,fun _ => (inv_pos.mpr dp).le,
    by simp [d,Fintype.card_ne_zero],fun r => program r b⟩
  have mean (x : Fin n→X) : A.mean (successAt L x)=fair (fun s => successAt L x (program s b)) := by
    simp [A,Lottery.mean,fair,d,←mul_sum,div_eq_inv_mul]
  have low : 1-tail n b∈guaranteedBudget L b := by
    refine ⟨A,fun _ _ _ => cut_depth _ _ _ _ _,?_⟩
    intro x;rw [mean]
    let e : Equiv.Perm (Fin n→R) := Equiv.piCongrRight (fun i => couple (x i))
    have score (s : Fin n→R) :
        1≤(if b<∑i,template (s i) then (1:ℝ) else 0)+successAt L x (program (e s) b) := by
      split
      · unfold successAt;split <;> norm_num
      · rename_i h;rw [zero_add,exec_good]
        exact (sum_le_sum (fun i _ => table_dom (x i) (s i))).trans (le_of_not_gt h)
    have total := sum_le_sum (s:=univ) (fun s _ => score s)
    rw [sum_add_distrib] at total
    have parts := div_le_div_of_nonneg_right total dp.le
    rw [add_div] at parts
    have norm : (∑_s : Fin n→R,(1:ℝ))/d=1 := by simp [d,Fintype.card_ne_zero]
    rw [norm] at parts
    change 1≤fair (fun s : Fin n→R => if b<∑i,template (s i) then (1:ℝ) else 0)+
      fair (fun s => successAt L x (program (e s) b)) at parts
    rw [template_tail,fair_equiv e (fun s => successAt L x (program s b))] at parts;linarith
  have s := le_csSup (budget_ceiling L b) low
  change 1-sSup (guaranteedBudget L b)≤_;linarith
#print axioms plant_upper
end QueryDiscount.Plant
