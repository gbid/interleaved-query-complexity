import QueryTaggedLastIid
namespace QueryDiscount.Missing
open Finset Cert
open scoped BigOperators
noncomputable def balanced (s : ℝ) (sn : 0≤s) (ss : s≤1) : Law X where
  p x := (if x.1 then s else 1-s)/2
  nn x := by split <;> linarith
  norm := by simp [X,Fintype.sum_prod_type]
theorem balanced_tag {s : ℝ} (sn : 0≤s) (ss : s≤1) : tagMass (balanced s sn ss) true=s := by
  simp [tagMass,balanced,Fintype.sum_bool];ring
theorem pay_none {s : ℝ} (sn : 0≤s) (ss : s≤1) {n} (u : Data (n+1)) :
    wt (balanced s sn ss) (plant u none)=((1-s)/2)^(n+1) := by simp [wt,balanced,plant,div_pow]
theorem pay_some {s : ℝ} (sn : 0≤s) (ss : s≤1) {n} (u : Data (n+1)) (j : Fin (n+1)) :
    wt (balanced s sn ss) (plant u (some j))=s/2*((1-s)/2)^n := by
  unfold wt;rw [Fin.prod_univ_succAbove _ j];simp [balanced,plant,Fin.ne_succAbove,div_pow]
theorem planted_inj {n} : Function.Injective (fun w : Option (Fin n)×Data n => plant w.2 w.1) := by
  rintro ⟨a,u⟩ ⟨b,v⟩ h
  have dataeq : u=v := funext (fun i => congrArg Prod.snd (congrFun h i))
  have tageq (i) := congrArg Prod.fst (congrFun h i)
  apply Prod.ext _ dataeq
  cases a with
  | none => cases b with
    | none => rfl
    | some j => have q := tageq j;simp [plant] at q
  | some i => have q := tageq i;cases b with
    | none => simp [plant] at q
    | some j => simpa [plant,eq_comm] using q
theorem fair_lower {s : ℝ} (sn : 0≤s) (ss : s≤1) (n) : envelope s n≤bayes (balanced s sn ss) n := by
  classical
  let p := balanced s sn ss
  let D := (Fintype.card (Data (n+1)):ℝ)
  let c := envelope s n/D
  have dp : 0<D := Nat.cast_pos.mpr Fintype.card_pos
  have ep : 0≤envelope s n := le_min (by positivity [sub_nonneg.mpr ss]) (by positivity [sub_nonneg.mpr ss])
  have cp : 0≤c := div_nonneg ep dp.le
  have card : D=(2:ℝ)^(n+1) := by simp [D,Data]
  have lowN : 2*c≤((1-s)/2)^(n+1) := by
    rw [div_pow,←card];change 2*(envelope s n/D)≤_
    rw [←mul_div_assoc];apply div_le_div_of_nonneg_right _ dp.le
    unfold envelope;linarith [min_le_left ((1-s)^(n+1)/2) (s*(1-s)^n)]
  have lowS : c≤s/2*((1-s)/2)^n := by
    have eq : s/2*((1-s)/2)^n=(s*(1-s)^n)/D := by rw [card,div_pow,pow_succ];ring
    rw [eq];exact div_le_div_of_nonneg_right (min_le_right _ _) dp.le
  apply all_bound
  intro T bd
  have g := mul_le_mul_of_nonneg_left (hard T (fun x => lt_of_le_of_lt (bd x) (by omega))) cp
  have each (j : Option (Fin (n+1))) (u : Data (n+1)) :
      (if j.isNone then 2*c else c)*loss T (plant u j) ≤ wt p (plant u j)*loss T (plant u j) := by
    apply mul_le_mul_of_nonneg_right _ (loss_non _ _)
    cases j with
    | none => exact (pay_none sn ss u).symm ▸ lowN
    | some j => exact (pay_some sn ss u j).symm ▸ lowS
  have emb := sum_le_sum_of_injOn (s:=(univ : Finset (Option (Fin (n+1))×Data (n+1)))) (t:=(univ : Finset (Word (n+1))))
    (fun w => plant w.2 w.1) planted_inj.injOn (fun _ _ => mem_univ _) (fun w _ => each w.1 w.2)
    (fun x _ _ => mul_nonneg (prod_nonneg (fun i _ => p.nn (x i))) (loss_non T x))
  rw [Fintype.sum_prod_type,Fintype.sum_option] at emb
  simp only [Option.isNone_none,Option.isNone_some,ite_true,Bool.false_eq_true,ite_false,←mul_sum] at emb
  change _≤avg p T at emb
  have scale : c*D=envelope s n := div_mul_cancel₀ _ dp.ne'
  change c*D≤_ at g
  rw [scale] at g
  exact g.trans (le_of_eq_of_le (by ring) emb)
theorem fair_exact {s : ℝ} (sn : 0≤s) (ss : s≤1) (n) : bayes (balanced s sn ss) n=envelope s n :=
  le_antisymm (by simpa only [balanced_tag] using iid_upper (balanced s sn ss) n) (fair_lower sn ss n)
#print axioms fair_exact
end QueryDiscount.Missing
