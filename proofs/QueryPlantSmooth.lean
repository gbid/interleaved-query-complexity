import QueryPlantExponent
namespace QueryDiscount.Plant
open Finset Filter
open scoped BigOperators Topology
noncomputable def smooth (δ : ℝ) (x : X) := (if critical x then (1-δ)/4 else 0)+δ/16
theorem smooth_min {δ : ℝ} (dp : 0<δ) (ds : δ<1) (x) : δ/16≤smooth δ x := by unfold smooth;split <;> linarith
theorem smooth_pos {δ : ℝ} (dp : 0<δ) (ds : δ<1) (x) : 0<smooth δ x := (by positivity : 0<δ/16).trans_le (smooth_min dp ds x)
theorem smooth_norm (δ : ℝ) : ∑x,smooth δ x=1 := by
  have count : (univ.filter fun x : X => critical x=true).card=4 := by decide
  unfold smooth;rw [sum_add_distrib,sum_ite, sum_const_zero,add_zero,sum_const,sum_const,count]
  simp [X,Q,Fintype.card_prod];ring
theorem variant_data {n} (u : Cube (J n)) (k : Option (J n)) (j : J n) (ok : k≠some j) :
    variant u k j.1 (j.2,true)=u j := by
  rcases j with ⟨i,b⟩;simp [variant,ok,positive]
theorem inject_variant {n} (k : Option (J n)) : Function.Injective (fun u : Cube (J n) =>
    (variant u k, k.elim false (fun j => u j))) := by
  intro u v eq;funext j
  by_cases hit : k=some j
  · subst k;exact congrArg Prod.snd eq
  · have h := congrFun (congrFun (congrArg Prod.fst eq) j.1) (j.2,true)
    simpa only [variant_data u k j hit,variant_data v k j hit] using h
theorem outside {n} (u : Cube (J n)) (k : Option (J n)) (i : Fin n) (none : ∀j : Bool,k≠some (i,j)) :
    critical (variant u k i)=true := by
  cases a : u (i,false) <;> cases b : u (i,true) <;> simp [critical,variant,positive,none,a,b]
theorem mass_dom {δ : ℝ} (dp : 0<δ) (ds : δ<1) {n} (u : Cube (J n)) (k : Option (J n)) :
    (δ/16)*((1-δ)/4)^n≤∏i,smooth δ (variant u k i) := by
  let a := (1-δ)/4
  let m := δ/16
  have ap : 0≤a := by dsimp [a];linarith
  have as_ : a≤1 := by dsimp [a];linarith
  have ms : m≤1 := by dsimp [m];linarith
  have mp : 0≤m := by dsimp [m];linarith
  have regular (i) (no : ∀j : Bool,k≠some (i,j)) : a≤smooth δ (variant u k i) := by
    rw [smooth,if_pos (outside u k i no)];dsimp [a];linarith
  change m*a^n≤_
  rw [show a^n=∏_i : Fin n,a by simp]
  cases k with
  | none =>
    have bound := prod_le_prod₀ (s:=(univ:Finset (Fin n))) (fun _ _ => ap) (fun i _ => regular i (by simp))
    exact (mul_le_of_le_one_left (prod_nonneg fun _ _ => ap) ms).trans bound
  | some j =>
    have bound := prod_le_prod₀ (s:=univ.erase j.1) (fun _ _ => ap) (fun i hi => regular i (by
      intro b h;have eq := congrArg Prod.fst (Option.some.inj h);exact (mem_erase.mp hi).1 eq.symm))
    rw [←prod_erase_mul _ _ (mem_univ j.1),←prod_erase_mul _ (fun i => smooth δ (variant u (some j) i)) (mem_univ j.1)]
    rw [mul_left_comm]
    exact mul_le_mul bound ((mul_le_of_le_one_right mp as_).trans (smooth_min dp ds _))
      (mul_nonneg mp ap) (prod_nonneg (fun _ _ => (smooth_pos dp ds _).le))
theorem smooth_finite {δ : ℝ} (dp : 0<δ) (ds : δ<1) {t : ℝ} (tp : 0≤t) (n) :
    (δ/16)*(1-δ)^n*tail n ⌊t*n⌋₊≤(2*(1+2*n):ℕ)*(1-bestSuccess (prior (smooth δ) (fun x => (smooth_pos dp ds x).le)) t n) := by
  classical
  let M := prior (smooth δ) (fun x => (smooth_pos dp ds x).le)
  let L := copies M (Fin n)
  let b := ⌊t*n⌋₊
  let c := δ/16*((1-δ)/4)^n
  have cp : 0≤c := by dsimp [c];positivity
  have norm : (∑x,L.mass x)=1 := by change (∑x : Fin n→X,∏i,smooth δ (x i))=1;rw [←Fintype.prod_sum];simp [smooth_norm]
  have local_bound (T : Tree (P n) (Fin n→Bool)) (fit : ∀x,T.depth L.test x≤b) :
      (δ/16)*(1-δ)^n*tail n b≤(2*(1+2*n):ℕ)*(1-successMass L (blocks univ n) T) := by
    let h (x : Fin n→X) := 1-successAt L x T
    have non x : 0≤h x := by unfold h successAt;split <;> norm_num
    let D := ∑x,L.mass x*h x
    have actual : D=1-successMass L (blocks univ n) T := by
      unfold D h;simp_rw [mul_sub,mul_one,sum_sub_distrib,norm];congr 1
      simp only [successMass,blocks,Fintype.piFinset_univ]
      apply sum_congr rfl;intro x _;unfold successAt accepted;split <;> simp
    have piece (k : Option (J n)) : ∑u : Cube (J n),c*h (variant u k)≤2*D := by
      let g (z : (Fin n→X)×Bool) := L.mass z.1*h z.1
      have sn := sum_le_sum_of_injOn (s:=(univ : Finset (Cube (J n)))) (t:=(univ : Finset ((Fin n→X)×Bool)))
        (fun u : Cube (J n) => (variant u k,k.elim false (fun j => u j))) (inject_variant k).injOn (fun _ _ => mem_univ _)
        (fun u _ => show c*h (variant u k)≤g _ from mul_le_mul_of_nonneg_right (mass_dom dp ds u k) (non _))
        (fun z _ _ => mul_nonneg (L.nonneg z.1) (non _))
      apply sn.trans_eq
      rw [Fintype.sum_prod_type];simp [g,D,←sum_mul,mul_comm (2:ℝ)]
    have comb := sum_le_sum (s:=univ) (fun k _ => piece k)
    rw [sum_comm] at comb
    have cover := sum_le_sum (s:=univ) (fun u _ => mul_le_mul_of_nonneg_left (defect_cover T fit u) cp)
    simp_rw [mul_sum] at cover
    let e := (encode grp bit T ∅).perm
    have rearr := Equiv.sum_comp e (fun u => ∑k : Option (J n),c*h (variant u k))
    change (∑u : Cube (J n),c*(if b<charge u then (1:ℝ) else 0))≤∑u : Cube (J n),∑k : Option (J n),c*h (variant (e u) k) at cover
    rw [rearr,←mul_sum] at cover
    have result := cover.trans comb
    rw [sum_const] at result
    have card : (Fintype.card (Cube (J n)):ℝ)=(4:ℝ)^n := by
      simp [Cube,J,Fintype.card_prod,mul_comm n 2];rw [pow_mul];norm_num
    have factor : (δ/16)*(1-δ)^n*tail n b=c*(∑u : Cube (J n),if b<charge u then (1:ℝ) else 0) := by
      rw [tail,card];unfold c;rw [div_pow];ring
    rw [factor,←actual]
    exact result.trans_eq (by simp [J,Fintype.card_prod];ring)
  have kp : 0<((2*(1+2*n):ℕ):ℝ) := by positivity
  have ub : bestSuccess M t n ≤ 1-((δ/16)*(1-δ)^n*tail n b)/((2*(1+2*n):ℕ):ℝ) := by
    apply csSup_le (achieved_nonempty M false tp n)
    rintro u ⟨T,fit,rfl⟩
    have l := local_bound T (fun x => Nat.le_floor (fit x))
    have div : ((δ/16)*(1-δ)^n*tail n b)/((2*(1+2*n):ℕ):ℝ)≤1-successMass L (blocks univ n) T :=
      (div_le_iff₀ kp).mpr (by simpa only [mul_comm (1-successMass L (blocks univ n) T)] using l)
    linarith
  have fin : ((δ/16)*(1-δ)^n*tail n b)/((2*(1+2*n):ℕ):ℝ)≤1-bestSuccess M t n := by linarith
  simpa only [mul_comm (1-bestSuccess M t n)] using (div_le_iff₀ kp).mp fin
#print axioms smooth_finite
end QueryDiscount.Plant
