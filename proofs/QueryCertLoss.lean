import QueryCertValue
namespace QueryDiscount.Cert
open Finset
open scoped BigOperators
variable {X Q Z I : Type} [Fintype X] [Fintype I] [DecidableEq I] [Fintype Q] [Fintype Z] [Nonempty Z]
noncomputable def loss (M : Model X Q Z) (S : Box X I) (T : Tree (I×Q) (I→Z)) :=
  mass M S-score (copies M I) 1 (Fintype.piFinset S) T
theorem child_box (M : Model X Q Z) (S : Box X I) (j : I×Q) (b : Bool) :
    Fintype.piFinset (next M S j b)=(Fintype.piFinset S).filter (fun x => M.test j.2 (x j.1)=b) :=
  (box_filter S j.1 (fun x => M.test j.2 x=b)).symm
theorem loss_ask (M : Model X Q Z) (S : Box X I) (j : I×Q) (a b) :
    loss M S (.ask j a b)=loss M (next M S j true) a+loss M (next M S j false) b := by
  have y : yes (copies M I) (Fintype.piFinset S) j=Fintype.piFinset (next M S j true) := by
    rw [child_box];rfl
  have n : no (copies M I) (Fintype.piFinset S) j=Fintype.piFinset (next M S j false) := by
    rw [child_box];ext x;simp only [no,copies,mem_filter];cases e : M.test j.2 (x j.1) <;> simp [e]
  unfold loss;rw [score_ask,←mass_split M S j,y,n];ring
theorem local_bounds (M : Model X Q Z) (U : Finset X) (z : Z) :
    0≤score M 1 U (.leaf z) ∧ score M 1 U (.leaf z)≤localMass M U := by
  constructor
  · apply sum_nonneg;intro x _;simp [Tree.output,Tree.depth];split <;> first | exact M.nonneg _ | exact le_rfl
  · apply sum_le_sum;intro x _;simp [Tree.output,Tree.depth];split <;> first | exact M.nonneg _ | exact le_rfl

theorem leaf_decoder (M : Model X Q Z) (S : Box X I) : ∃z,loss M S (.leaf z)≤stop M S := by
  classical
  by_cases g : good M S
  · have available := g
    choose z hz using available
    refine ⟨z,?_⟩;rw [loss,leaf_factor,stop,if_pos g]
    have eq (i : I) : score M 1 (S i) (.leaf (z i))=localMass M (S i) := by
      apply sum_congr rfl;intro x hx;simp [Tree.output,Tree.depth,hz i x hx]
    simp [eq,mass]
  · let z := fun _ : I => Classical.choice ‹Nonempty Z›
    refine ⟨z,?_⟩;rw [loss,leaf_factor,stop,if_neg g]
    linarith [prod_nonneg (s:=univ) (fun i _ => (local_bounds M (S i) (z i)).1)]
theorem wrong_atom (M : Model X Q Z) (S : Box X I) (i : I) (z : Z) {m : ℝ} (mp : 0≤m)
    (floor : ∀x,m≤M.mass x) (norm : ∑x,M.mass x=1) (bad : ¬known M (S i)) :
    score M 1 (S i) (.leaf z)≤(1-m)*localMass M (S i) := by
  classical
  have wrong : ∃x∈S i,M.valid x z≠true := by by_contra! h;exact bad ⟨z,h⟩
  obtain ⟨x,mem,wx⟩ := wrong
  have defic : localMass M (S i)-score M 1 (S i) (.leaf z)=
      ∑y∈S i,if M.valid y z then 0 else M.mass y := by
    unfold localMass score;rw [←sum_sub_distrib];apply sum_congr rfl;intro y _
    simp only [Tree.output,Tree.depth,pow_zero,mul_one];split <;> simp
  have b := single_le_sum (s:=S i) (f:=fun y => if M.valid y z then 0 else M.mass y)
    (fun y _ => by split <;> first | exact le_rfl | exact M.nonneg y) mem
  rw [if_neg wx,←defic] at b
  have sm : localMass M (S i)≤1 := (sum_le_univ_sum_of_nonneg (fun y => M.nonneg y)).trans_eq norm
  nlinarith [floor x,mul_nonneg mp (sub_nonneg.mpr sm)]
theorem leaf_lower (M : Model X Q Z) (S : Box X I) (z : I→Z) {m : ℝ} (mp : 0≤m)
    (floor : ∀x,m≤M.mass x) (norm : ∑x,M.mass x=1) : m*stop M S≤loss M S (.leaf z) := by
  classical
  rw [loss,leaf_factor];unfold stop
  have loc (i : I) := local_bounds M (S i) (z i)
  by_cases g : good M S
  · rw [if_pos g,mul_zero]
    exact sub_nonneg.mpr (prod_le_prod₀ (fun i _ => (loc i).1) (fun i _ => (loc i).2))
  · rw [if_neg g]
    obtain ⟨i,hi⟩ := not_forall.mp g
    have le := wrong_atom M S i (z i) mp floor norm hi
    let a j := score M 1 (S j) (.leaf (z j))
    let v j := localMass M (S j)
    let rest := ∏j∈univ.erase i,v j
    have rem := prod_le_prod₀ (s:=univ.erase i) (fun j _ => (loc j).1) (fun j _ => (loc j).2)
    have pos : 0≤rest := prod_nonneg (fun j _ => sum_nonneg (fun x _ => M.nonneg x))
    have mult : (∏j∈univ.erase i,a j)*a i≤rest*((1-m)*v i) := mul_le_mul rem le (loc i).1 pos
    change m*(∏j,v j)≤(∏j,v j)-(∏j,a j)
    rw [←prod_erase_mul univ v (mem_univ i),←prod_erase_mul univ a (mem_univ i)]
    change m*(rest*v i)≤rest*v i-_
    linarith [show rest*((1-m)*v i)=rest*v i-m*(rest*v i) by ring]
end QueryDiscount.Cert
