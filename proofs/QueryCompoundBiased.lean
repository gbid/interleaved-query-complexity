import QueryCompoundPilot
namespace QueryDiscount.Faces
open Finset Cert
open scoped BigOperators

noncomputable def coinM (r : ℝ) (rp : 0≤r) (rh : r≤1) (s : Bool) : Model Bool Bool Bool :=
  ⟨fun x => if x then r else 1-r,fun x => by split <;> linarith,
   fun q x => (s==q) && x,fun x z => decide (x=z)⟩

noncomputable def free {n} (B : Box Bool (Fin n)) := univ.filter (fun i => B i=univ)

theorem cert_unread {n} (r : ℝ) (rp : 0≤r) (rh : r≤1) (s : Bool)
    (k : ℕ) (B : Box Bool (Fin n)) (more : k<(free B).card) :
    Cert.value (coinM r rp rh s) k B=mass (coinM r rp rh s) B := by
  let M := coinM r rp rh s
  change Cert.value M k B=mass M B
  have stopfull (V : Box Bool (Fin n)) (h : 0<(free V).card) : stop M V=mass M V := by
    obtain ⟨i,hi⟩ := card_pos.mp h
    have e : V i=univ := (mem_filter.mp hi).2
    have bad : ¬good M V := by
      intro g;obtain ⟨z,hz⟩ := g i
      have yes := hz (!z) (by rw [e];simp)
      cases z <;> simp [M,coinM] at yes
    simp [stop,bad]
  induction k generalizing B with
  | zero => exact stopfull B more
  | succ k ih =>
    apply le_antisymm (bounds M _ B).2
    apply floor_value M _ B
    · exact le_of_eq (stopfull B (by omega)).symm
    · intro j
      have remain (b : Bool) : k<(free (next M B j b)).card := by
        have sub : (free B).erase j.1⊆free (next M B j b) := by
          intro i hi
          have a := mem_erase.mp hi
          exact mem_filter.mpr ⟨mem_univ _,by simpa [next,a.1] using (mem_filter.mp a.2).2⟩
        have size := card_le_card sub
        by_cases present : j.1∈free B
        · rw [card_erase_of_mem present] at size;omega
        · rw [erase_eq_of_notMem present] at size;omega
      rw [ih _ (remain true),ih _ (remain false),mass_split]

def boxOf {n} (S : Finset (Fin n)) : Box Bool (Fin n) := fun i => if i∈S then {false} else univ

theorem box_free {n} (S : Finset (Fin n)) : (free (boxOf S)).card=n-S.card := by
  have e : free (boxOf S)=univ \ S := by
    ext i
    by_cases h : i∈S <;> simp [free,boxOf,h,Finset.ext_iff]
  rw [e,card_sdiff_of_subset (subset_univ _)]
  simp

theorem box_weight {n} (r : ℝ) (rp : 0≤r) (rh : r≤1) (s : Bool) (S : Finset (Fin n)) :
    mass (coinM r rp rh s) (boxOf S)=(1-r)^S.card := by
  unfold mass
  calc
    _ = ∏i : Fin n,(if i∈S then 1-r else 1) := by
      apply prod_congr rfl;intro i _
      by_cases h : i∈S <;> simp [boxOf,h,localMass,coinM] <;> ring
    _ = _ := by rw [prod_ite_mem_eq];simp

noncomputable def badWeight {n} (r : ℝ) (s : Bool) (T : Solver n) (U : Finset (Data n)) :=
  ∑u∈U,(∏i,if u i then r else 1-r) * (if T.output (test s) u=u then 0 else 1)

theorem actual_loss {n} (r : ℝ) (rp : 0≤r) (rh : r≤1) (s : Bool) (T : Solver n) (B : Box Bool (Fin n)) :
    loss (coinM r rp rh s) B T=badWeight r s T (Fintype.piFinset B) := by
  classical
  unfold loss mass localMass score badWeight
  rw [prod_univ_sum,←sum_sub_distrib]
  apply sum_congr rfl;intro u _
  have ok : ((copies (coinM r rp rh s) (Fin n)).valid u (T.output (test s) u)=true) ↔ T.output (test s) u=u := by
    simp only [copies,coinM,decide_eq_true_eq]
    constructor
    · intro h;funext i;exact (h i).symm
    · intro h i;rw [h]
  change _ - (if (copies (coinM r rp rh s) (Fin n)).valid u (T.output (test s) u) then _ else _) = _
  by_cases h : T.output (test s) u=u
  · have v := ok.mpr h;simp [v,h,copies,coinM]
  · have v : (copies (coinM r rp rh s) (Fin n)).valid u (T.output (test s) u)=false := Bool.eq_false_iff.mpr (fun z => h (ok.mp z))
    have all : ¬∀i,u i=T.output (test s) u i := fun z => h (funext (fun i => (z i).symm))
    simp [h,copies,coinM,all]

theorem biased_face {n m : ℕ} (hm : m<n) (r : ℝ) (rp : 0≤r) (rh : r≤1) (T : Solver n)
    (cap : ∀s u,T.depth (test s) u≤n+m) :
    ∃s : Bool,min r (1-r)*(1-r)^m≤badWeight r s T univ := by
  classical
  let k := 2*m+1
  let L := missTrace k T
  have len := prefix_length k T
  obtain ⟨s,hs⟩ : ∃s : Bool,(live L s).length≤m := by
    by_cases h : (live L false).length≤m
    · exact ⟨false,h⟩
    · refine ⟨true,?_⟩
      have hh := split_length L
      have le : L.length≤2*m+1 := len.1
      omega
  let S := (live L s).toFinset
  let B := boxOf S
  let M := coinM r rp rh s
  have sm : S.card≤m := (List.toFinset_card_le _).trans hs
  have rp' (u) (hu : u∈Fintype.piFinset B) := replay (test s) u k T (by
    intro q hq
    by_cases eq : q.2=s
    · have hmem : q.1∈S := List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,List.mem_filter.mpr ⟨hq,by simp [eq]⟩,rfl⟩)
      have v := Fintype.mem_piFinset.mp hu q.1
      simp [B,boxOf,hmem] at v
      simp [test,eq,v]
    · simp [test,Ne.symm eq])
  let D := n-m-1
  have suffix : fits M B (rest k T) D := by
    intro u hu
    change (rest k T).depth (test s) u≤D
    obtain h|⟨z,h⟩ := len.2
    · have src := cap s u
      rw [(rp' u hu).2,h] at src
      dsimp [k] at src
      dsimp [D,k]
      omega
    · simp [h,Tree.depth]
  have pos : 0≤min r (1-r) := le_min rp (by linarith)
  have gr : D<(free B).card := by rw [show (free B).card=n-S.card from box_free S];dsimp [D];omega
  have lower := physical_bound M pos (fun x => by cases x <;> simp [M,coinM]) (by simp [M,coinM]) (rest k T) D B suffix
  rw [cert_unread r rp rh s D B gr,box_weight,actual_loss] at lower
  have eqW : badWeight r s (rest k T) (Fintype.piFinset B)=badWeight r s T (Fintype.piFinset B) := by
    unfold badWeight;apply sum_congr rfl;intro u hu;rw [(rp' u hu).1]
  rw [eqW] at lower
  have prob : (1-r)^m≤(1-r)^S.card := pow_le_pow_of_le_one (by linarith) (by linarith) sm
  refine ⟨s,(mul_le_mul_of_nonneg_left prob pos).trans (lower.trans ?_)⟩
  apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
  intro u _ _
  apply mul_nonneg
  · apply prod_nonneg;intro i _;split <;> linarith
  · split <;> norm_num

theorem nnWeight {n} (r : ℝ) (rp : 0≤r) (rh : r≤1) (s : Bool) (T : Solver n) (U) :
    0≤badWeight r s T U := by
  apply sum_nonneg;intro u _
  apply mul_nonneg
  · apply prod_nonneg;intro i _;split <;> linarith
  · split <;> norm_num

theorem biased_lottery {n m : ℕ} (hm : m<n) (r : ℝ) (rp : 0≤r) (rh : r≤1)
    (A : Lottery (Queries n) (Data n)) (cap : ∀j∈A.coins,∀s u,(A.policy j).depth (test s) u≤n+m) :
    min r (1-r)*(1-r)^m/2 ≤ max (A.mean (fun T => badWeight r false T univ))
                                 (A.mean (fun T => badWeight r true T univ)) := by
  let L (s : Bool) (T : Solver n) := badWeight r s T univ
  let z := min r (1-r)*(1-r)^m
  have H := A.mono (fun _ => z) (fun T => L false T+L true T) (by
    intro i hi
    obtain ⟨s,h⟩ := biased_face hm r rp rh (A.policy i) (cap i hi)
    cases s <;> dsimp [L,z] <;> linarith [nnWeight r rp rh false (A.policy i) univ,nnWeight r rp rh true (A.policy i) univ])
  rw [A.mean_const] at H
  have c : z≤A.mean (L false)+A.mean (L true) := by simpa [Lottery.mean,mul_add,sum_add_distrib] using H
  change z/2≤max (A.mean (L false)) (A.mean (L true))
  linarith [le_max_left (A.mean (L false)) (A.mean (L true)),le_max_right (A.mean (L false)) (A.mean (L true))]

theorem biased_pilot {n} (r : ℝ) (rp : 0≤r) (rh : r≤1) (s : Bool) (P C : List (Fin n))
    (cover : ∀i,i∈P ∨ i∈C) :
    badWeight r s (pilot P C false) univ+badWeight r s (pilot P C true) univ ≤ (1-r)^P.toFinset.card := by
  classical
  let S := P.toFinset
  let w (u : Data n) := ∏i,if u i then r else 1-r
  have pos (u) : 0≤w u := prod_nonneg (fun _ _ => by split <;> linarith)
  have weight : (∑u∈zeros S,w u)=(1-r)^S.card := by
    have eq := box_weight r rp rh s S
    unfold mass localMass at eq
    rw [prod_univ_sum] at eq
    exact eq
  have no : badWeight r s (pilot P C s) univ=0 := by
    unfold badWeight;apply sum_eq_zero;intro u _
    simp [pilot_correct s s u P C cover (Or.inr rfl)]
  have other (c : Bool) : badWeight r s (pilot P C c) univ ≤ ∑u∈zeros S,w u := by
    have f : (univ:Finset (Data n)).filter (fun u => u∈zeros S)=zeros S := by ext u;simp
    rw [←f,sum_filter]
    apply sum_le_sum;intro u _
    by_cases h : u∈zeros S
    · simp [h,w];split <;> simp [pos,w] at *
    · have ex : ∃i∈P,u i=true := by
        by_contra! no
        apply h;apply Fintype.mem_piFinset.mpr;intro i
        by_cases present : i∈P
        · simp [S,present,no i present]
        · simp [S,present]
      simp [h,pilot_correct s c u P C cover (Or.inl ex)]
  have bound (c : Bool) := (other c).trans_eq weight
  cases s <;> simp_all [S]

#print axioms biased_lottery
#print axioms biased_pilot
#print axioms biased_face
end QueryDiscount.Faces
