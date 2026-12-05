import QueryGroupedPrograms
namespace QueryDiscount
open Finset
open scoped BigOperators
variable {R : Type} [Fintype R] [Nonempty R]
open Classical in
theorem universal_coins (n : ℕ) :
    ∃ U : (Fin n → R) → ℝ,(∀ r,0≤U r) ∧ (∑ r,U r)=1 ∧
      ∀ p : R→ℝ,(∀ i,0≤p i) → (∑ i,p i)=1 → ∀ r,
        (∏ i,p (r i)) ≤ (n+1:ℝ)^(Fintype.card R)*U r := by
  classical
  let key (r : Fin n → R) (a : R) : Fin (n+1) :=
    ⟨(univ.filter (fun i => r i=a)).card,Nat.lt_succ_of_le (by simpa using card_filter_le univ (fun i => r i=a))⟩
  let fiber (k : R→Fin (n+1)) := univ.filter (fun r => key r=k)
  let S := (univ:Finset (Fin n→R)).image key
  let U (r : Fin n → R) := (S.card:ℝ)⁻¹*((fiber (key r)).card:ℝ)⁻¹
  have ne : 0<(S.card:ℝ) := by exact_mod_cast card_pos.mpr (univ_nonempty.image key)
  have fne (k) (hk : k∈S) : 0<((fiber k).card:ℝ) := by
    obtain ⟨r,_,eq⟩ := mem_image.mp hk
    exact_mod_cast card_pos.mpr (show (fiber k).Nonempty from ⟨r,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
  have bound : (S.card:ℝ) ≤ (n+1:ℝ)^(Fintype.card R) := by
    have le := card_le_univ S
    simpa using (by exact_mod_cast le : (S.card:ℝ) ≤ (Fintype.card (R→Fin (n+1)):ℝ))
  have Upos (r) : 0≤U r := by dsimp [U];positivity
  refine ⟨U,Upos,?_,?_⟩
  · rw [←sum_fiberwise_of_maps_to (s:=univ) (t:=S) (g:=key) (fun r _ => mem_image.mpr ⟨r,mem_univ _,rfl⟩) U]
    have eq (k) (hk : k∈S) : ∑ r∈fiber k,U r=(S.card:ℝ)⁻¹ := by
      calc
        _ = ∑ _r ∈ fiber k,(S.card:ℝ)⁻¹*((fiber k).card:ℝ)⁻¹ := by
          apply sum_congr rfl;intro r hr;exact congrArg (fun q => (S.card:ℝ)⁻¹*((fiber q).card:ℝ)⁻¹) (mem_filter.mp hr).2
        _ = _ := by simp [mul_left_comm (↑(fiber k).card:ℝ), (fne k hk).ne']
    change (∑ k∈S,∑ r∈fiber k,U r)=1
    rw [sum_congr rfl eq];simp [ne.ne']
  intro p pn hp r
  let l (r : Fin n→R) := ∏ i,p (r i)
  have fact (r) : l r = ∏ a,p a^((key r a):ℕ) := by
    simpa [key,l] using (prod_fiberwise' univ r p).symm
  have same {r v : Fin n→R} (eq : key r=key v) : l r=l v := by rw [fact,fact,eq]
  have total : ∑ r,l r=1 := by unfold l;rw [←Fintype.prod_sum];simp [hp]
  have fmass : ((fiber (key r)).card:ℝ)*l r≤1 := by
    calc
      _ = ∑ v∈fiber (key r),l r := by simp
      _ = ∑ v∈fiber (key r),l v := by
        apply sum_congr rfl;intro v hv;exact (same (mem_filter.mp hv).2).symm
      _ ≤ ∑ v,l v := sum_le_univ_sum_of_nonneg (fun v => prod_nonneg (fun i _ => pn (v i)))
      _ = 1 := total
  have fn := fne (key r) (mem_image.mpr ⟨r,mem_univ _,rfl⟩)
  calc
    _ ≤ ((fiber (key r)).card:ℝ)⁻¹ := by rw [←one_div];apply (le_div_iff₀ fn).mpr;simpa [l,mul_comm] using fmass
                                           
    _ = (S.card:ℝ)*U r := by dsimp [U];rw [←mul_assoc,mul_inv_cancel₀ ne.ne',one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right bound (Upos r)
theorem universal_capped {X Q Z : Type} (M : Model X Q Z)
    (A : R → Tree Q Z) (z : Z) (n b : ℕ) :
    ∃ B : Lottery (Fin n×Q) (Fin n→Z),
      (∀ r ∈ B.coins,∀ x,(B.policy r).depth (copies M (Fin n)).test x≤b) ∧
      ∀ p : R→ℝ,∀ pn : ∀ i,0≤p i,∀ ps : (∑ i,p i)=1,∀ x : Fin n→X,
        (cappedLottery A p pn ps z n b).mean (successAt (copies M (Fin n)) x) ≤
          (n+1:ℝ)^(Fintype.card R)*B.mean (successAt (copies M (Fin n)) x) := by
  obtain ⟨U,up,us,dom⟩ := universal_coins (R:=R) n
  let B : Lottery (Fin n×Q) (Fin n→Z) :=
    ⟨Fin n→R,univ,U,up,us,fun r => (separate n (fun i => A (r i))).cut (fun _ => z) b⟩
  refine ⟨B,fun _ _ _ => cut_depth _ _ _ _ _,?_⟩
  intro p pn ps x
  unfold Lottery.mean;rw [mul_sum]
  apply sum_le_sum;intro r _
  rw [←mul_assoc]
  apply mul_le_mul_of_nonneg_right (dom p pn ps r)
  unfold successAt;split <;> norm_num

#print axioms universal_coins
#print axioms universal_capped
end QueryDiscount
