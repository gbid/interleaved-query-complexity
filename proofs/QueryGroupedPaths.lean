import QueryTypePaths
namespace QueryTypes
open Finset
open scoped BigOperators
variable {G : Type} [Fintype G] {J : G → Type} [∀ g,Fintype (J g)]
open Classical in
theorem grouped_tilted_lower (p a : (g : G) → J g → ℝ)
    (cn : ∀ g j,0<p g j) (norm : ∀ g,∑ j,p g j=1)
    (d : (g : G) → J g → ℕ) (j : (g : G) → J g) (least : ∀ g i,d g (j g)≤d g i)
    (n : G → ℕ) (m V : G → ℝ) (s budget : ℝ)
    (sp : 0≤s) (vp : ∀ g,0≤V g) (rel : ∀ g i,a g i=V g*Real.exp (s*d g i)*p g i)
    (mean : ∀ g,∑ i,p g i*d g i=m g)
    (fits : ∑ g,m g*n g≤budget) (active : s=0 ∨ (∑ g,m g*n g)=budget) :
    (∏ g,V g^(n g))*Real.exp (s*budget) ≤
      (∏ g,(n g+1:ℝ)^(Fintype.card (J g))*
        ((1+((Fintype.card (J g):ℝ)+1)/p g (j g))^(Fintype.card (J g))*Real.exp (s*∑ i,(d g i:ℝ)))) *
      ∑ z : (g : G) → Fin (n g) → J g,
        if (∑ g, ∑ i,(d g (z g i):ℝ)) ≤ budget then ∏ g,∏ i,a g (z g i) else 0 := by
  classical
  let C (g : G) := (n g+1:ℝ)^(Fintype.card (J g))*
    ((1+((Fintype.card (J g):ℝ)+1)/p g (j g))^(Fintype.card (J g))*Real.exp (s*∑ i,(d g i:ℝ)))
  let weight (g : G) (z : Fin (n g) → J g) :=
    if (∑ i,(d g (z i):ℝ)) ≤ m g*n g then ∏ i,a g (z i) else 0
  have cp (g : G) : 0≤C g := by dsimp [C];positivity [cn g (j g)]
  have an (g : G) (i : J g) : 0≤a g i := by rw [rel];positivity [vp g,cn g i]
  have wn (g : G) (z : Fin (n g) → J g) : 0≤weight g z := by
    unfold weight;split <;> first | exact prod_nonneg (fun _ _ => an _ _) | exact le_rfl
  have each (g : G) : (V g*Real.exp (s*m g))^(n g) ≤ C g*∑ z,weight g z := by
    by_cases np : 0<n g
    · exact iid_tilted_lower_uniform (p g) (a g) (cn g) (norm g) (d g) (j g) (least g)
              (m g) s (V g) sp (vp g) (rel g) (mean g).le (Or.inr (mean g)) (n g) np
    have nz : n g=0 := by omega
    letI : IsEmpty (Fin (n g)) := by rw [nz];infer_instance
    have eq (z : Fin (n g)→J g) : weight g z=1 := by simp [weight,nz]
    simp only [eq,sum_const,card_univ,nsmul_eq_mul] 
    have nc : Fintype.card (Fin (n g)→J g)=1 := by simp [Fintype.card_pi,nz]
    rw [nc,nz];simp only [pow_zero,Nat.cast_one,one_mul,mul_one]
    dsimp [C]; rw [nz];simp only [Nat.cast_zero,zero_add,one_pow,one_mul]
    apply one_le_mul_of_one_le_of_one_le
    · apply one_le_pow₀;have nn : 0≤((Fintype.card (J g):ℝ)+1)/p g (j g) := by positivity [cn g (j g)]
      linarith
    · exact Real.one_le_exp (mul_nonneg sp (sum_nonneg (fun _ _ => Nat.cast_nonneg _)))
  have f : (∏ g,(V g*Real.exp (s*m g))^(n g)) = (∏ g,V g^(n g))*Real.exp (s*budget) := by
    simp_rw [mul_pow,←Real.exp_nat_mul];rw [prod_mul_distrib,←Real.exp_sum]
    congr 2
    have e : (∑ g,(n g:ℝ)*(s*m g))=s*∑ g,m g*n g := by
      rw [mul_sum];apply sum_congr rfl;intro _ _;ring
    rw [e];rcases active with rfl|e <;> simp [*]
  rw [←f]
  have lower := prod_le_prod₀ (s:=(univ:Finset G))
    (fun g _ => pow_nonneg (mul_nonneg (vp g) (Real.exp_nonneg _)) (n g)) (fun g _ => each g)
  rw [prod_mul_distrib,Fintype.prod_sum] at lower
  apply lower.trans;apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun g _ => cp g))
  apply sum_le_sum;intro z _
  by_cases small : ∀ g,(∑ i,(d g (z g i):ℝ))≤m g*n g
  · have total := (sum_le_sum (s:=univ) (fun g _ => small g)).trans fits
    simp [weight,small,total]
  · obtain ⟨g,fail⟩ := not_forall.mp small
    rw [prod_eq_zero (mem_univ g) (show weight g (z g)=0 from if_neg fail)]
    split <;> first | exact prod_nonneg (fun _ _ => prod_nonneg fun _ _ => an _ _) | exact le_rfl
#print axioms grouped_tilted_lower
end QueryTypes
