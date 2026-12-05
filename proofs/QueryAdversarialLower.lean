import QueryHistogramReplay
namespace QueryDiscount.Histogram
open Finset
open scoped BigOperators
variable {X Q Z R : Type} [Fintype X] [Fintype R] [Nonempty R]

theorem row_constant {I : Type} [Fintype I] {k n a D : ℕ} (kn : k≤n) (card : Fintype.card I≤a)
    (d : I→ℕ) (bounded : ∀j,d j≤D) {s K p u : ℝ} (sp : 0≤s) (cap : s≤K) (up : 0<u) (pl : u≤p) :
    (k+1:ℝ)^(Fintype.card I)*((1+((Fintype.card I:ℝ)+1)/p)^(Fintype.card I)*Real.exp (s*∑j,(d j:ℝ))) ≤
      (n+1:ℝ)^a*((1+((a:ℝ)+1)/u)^a*Real.exp (K*(a:ℝ)*D)) := by
  have ka : (k:ℝ)≤n := by exact_mod_cast kn
  have ja : (Fintype.card I:ℝ)≤a := by exact_mod_cast card
  have jp : 0<p := up.trans_le pl
  have nm : (k+1:ℝ)^(Fintype.card I)≤(n+1:ℝ)^a :=
    (pow_le_pow_left₀ (by positivity) (by linarith : (k+1:ℝ)≤n+1) _).trans (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n]) card)
  have f : ((Fintype.card I:ℝ)+1)/p ≤ ((a:ℝ)+1)/u :=
    div_le_div₀ (by positivity) (by linarith) up pl
  have f1 : 1≤(1+((a:ℝ)+1)/u) := by
    have nn : 0≤((a:ℝ)+1)/u := by positivity
    linarith
  have nt : (1+((Fintype.card I:ℝ)+1)/p)^(Fintype.card I) ≤ (1+((a:ℝ)+1)/u)^a :=
    (pow_le_pow_left₀ (by positivity) (show 1+((Fintype.card I:ℝ)+1)/p ≤ 1+((a:ℝ)+1)/u by linarith) _).trans (pow_le_pow_right₀ f1 card)
  have sum : (∑j,(d j:ℝ)) ≤ (a:ℝ)*D := by
    calc
      _ ≤ ∑_j : I,(D:ℝ) := sum_le_sum (fun j _ => Nat.cast_le.mpr (bounded j))
      _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right ja (Nat.cast_nonneg D)
  have ex : Real.exp (s*∑j,(d j:ℝ))≤Real.exp (K*(a:ℝ)*D) :=
    Real.exp_le_exp.mpr (by rw [mul_assoc];exact mul_le_mul cap sum (by positivity) (sp.trans cap))
  exact mul_le_mul nm (mul_le_mul nt ex (Real.exp_nonneg _) (by positivity)) (by positivity) (by positivity)

open Classical in
theorem finite_budget_lower [Nonempty X] (M : Model X Q Z) (A : R→Tree Q Z) (z : Z)
    (guess : (x : X)→ ok (validity M A x)) (dg : ∀x,visits M A x (guess x).val=0)
    (D : ℕ) (maxd : ∀x j,visits M A x j≤D) (n : ℕ) (np : 0<n)
    (t H δ K : ℝ) (Hp : 0≤H) (pos : 0<δ) (small : δ≤1) (kp : 0≤K)
    (large : 1<(δ/Fintype.card R)*Real.exp (K*t))
    (hard : ∀s,0≤s → ∃ q ∈ stdSimplex ℝ R,∀ x,H≤atom (coeff M A) (rates M A t) q s x) :
    let a := Fintype.card R
    ∃ B : Lottery (Fin n×Q) (Fin n→Z),
      (∀r∈B.coins,∀x,(B.policy r).depth (copies M (Fin n)).test x≤⌊t*n⌋₊) ∧
      ∀x,((1-δ)*H)^n ≤
        ((n+1:ℝ)^a*((1+((a:ℝ)+1)/(δ/a))^a*Real.exp (K*(a:ℝ)*D)))^(Fintype.card X)*
        (n+1:ℝ)^a*B.mean (successAt (copies M (Fin n)) x) := by
  classical
  intro a
  letI : Nonempty (Fin n) := ⟨⟨0,np⟩⟩
  have ap : (0:ℝ)<a := by exact_mod_cast Fintype.card_pos (α:=R)
  have u := div_pos pos ap
  obtain ⟨B,bd,univB⟩ := universal_capped M A z n ⌊t*n⌋₊
  refine ⟨B,bd,?_⟩;intro x
  let C (i : Fin n) := coeff M A (x i)
  let d (i : Fin n) := rates M A t (x i)
  have cn (i j) : 0≤C i j := by unfold C coeff;split <;> norm_num
  have cb (i j) : C i j≤1 := by unfold C coeff;split <;> norm_num
  have free (i) : ∃j,C i j=1 ∧ d i j=t := by
    refine ⟨(guess (x i)).val,?_,?_⟩
    · simp [C,coeff,(guess _).property]
    · simp [d,rates,dg]
  obtain ⟨s,hs,p,hp,saddle,slope,pin⟩ := saddle_with_budget C d cn cb t free pos small kp large
  let w := smooth δ p
  have floorw (j) : δ/a≤w j := le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr small) (hp.1 j))
  have wp (j) : 0<w j := u.trans_le (floorw j)
  have wn : ∑j,w j=1 := by simp [w,smooth,sum_add_distrib,←mul_sum,hp.2];field_simp;ring
  have replay := histogram_replay M A w wp wn guess dg z n x s t hs.1 slope pin
  let U := (n+1:ℝ)^a*((1+((a:ℝ)+1)/(δ/a))^a*Real.exp (K*(a:ℝ)*D))
  have coef := prod_le_prod₀ (s:=(univ:Finset X))
    (g:=fun _ => U)
    (f:=fun v => (Fintype.card {i // x i=v}+1:ℝ)^(Fintype.card (ok (validity M A v)))*
      ((1+((Fintype.card (ok (validity M A v)):ℝ)+1)/law w (validity M A v) (visits M A v) s (guess v))^(Fintype.card (ok (validity M A v)))*
      Real.exp (s*∑j : ok (validity M A v),(visits M A v j.val:ℝ)))) (by
        intro v _;have pn := (row_certificate w wp wn _ _ (guess v) (dg v) s t hs.1).2.2.1 (guess v)
        positivity) (by
        intro v _
        apply row_constant (by simpa using Fintype.card_subtype_le (fun i : Fin n => x i=v))
          (Fintype.card_subtype_le _) _ (fun j => maxd v j.val) hs.1 hs.2.le u
        exact (floorw _).trans (row_certificate w wp wn _ _ (guess v) (dg v) s t hs.1).2.2.2.2.1)
  have bp : 0≤(cappedLottery A w (fun r => (wp r).le) wn z n ⌊t*n⌋₊).mean (successAt (copies M (Fin n)) x) := by
    apply sum_nonneg;intro r _
    apply mul_nonneg ((cappedLottery A w (fun r => (wp r).le) wn z n ⌊t*n⌋₊).nonneg r);unfold successAt;split <;> norm_num
  have target : Real.exp (logScore C d w s) ≤ U^(Fintype.card X)*(n+1:ℝ)^a*B.mean (successAt (copies M (Fin n)) x) := by
    apply replay.trans
    have le := mul_le_mul coef (univB w (fun r => (wp r).le) wn x) bp (prod_nonneg (fun _ _ => by dsimp [U];positivity))
    simpa [mul_assoc,a] using le
  apply le_trans _ target
  obtain ⟨q,hq,optimal⟩ := hard s hs.1
  have qpos (j) : 0<smooth δ q j := add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr small) (hq.1 j)) u
  have rowpos (i) : 0<atom C d (smooth δ q) s i := by
    obtain ⟨j,h,_⟩ := free i
    apply sum_pos' (fun j _ => mul_nonneg (mul_nonneg (qpos j).le (cn i j)) (Real.exp_nonneg _))
    exact ⟨j,mem_univ _,mul_pos (mul_pos (qpos j) (h.symm ▸ zero_lt_one)) (Real.exp_pos _)⟩
  have each (i) : (1-δ)*H≤atom C d (smooth δ q) s i := by
    apply (mul_le_mul_of_nonneg_left (optimal (x i)) (sub_nonneg.mpr small)).trans
    unfold atom;rw [mul_sum];apply sum_le_sum;intro j _
    change (1-δ)*(q j*C i j*Real.exp (s*d i j)) ≤ _
    rw [←mul_assoc,←mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right u.le) (cn i j)) (Real.exp_nonneg _)
  have upper := Real.exp_le_exp.mpr (saddle s ⟨hs.1,hs.2.le⟩ q hq)
  apply le_trans _ upper
  unfold logScore;rw [Real.exp_sum]
  calc
    _ = ∏ _i : Fin n,(1-δ)*H := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => mul_nonneg (sub_nonneg.mpr small) Hp)
      (fun i _ => (each i).trans_eq (Real.exp_log (rowpos i)).symm)
#print axioms finite_budget_lower
end QueryDiscount.Histogram
