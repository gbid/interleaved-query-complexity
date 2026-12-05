import QueryAdversarialPoly
namespace QueryDiscount
open Finset
open scoped BigOperators
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

noncomputable def adversarialPrice (M : Model X Q Z) (t s : ℝ) :=
  Real.exp (s*t)*sSup (guaranteedDiscount M (Real.exp (-s)))

theorem uniform_guess (M : Model X Q Z) (total : ∀x,∃z,M.valid x z=true) (h : ℝ) :
    (Fintype.card Z:ℝ)⁻¹ ∈ guaranteedDiscount M h := by
  classical
  have one : (0:ℝ)<Fintype.card Z := by exact_mod_cast Fintype.card_pos (α:=Z)
  let A : Lottery Q Z := ⟨Z,univ,fun _ => (Fintype.card Z:ℝ)⁻¹,by simp,
    by simp [one.ne'],Tree.leaf⟩
  refine ⟨A,?_⟩;intro x
  obtain ⟨z,hz⟩ := total x
  have le := single_le_sum (s:=(univ:Finset Z))
    (f:=fun r => A.prob r*discountedAt M h x (A.policy r))
    (fun r _ => by unfold discountedAt;simp only [A,Tree.depth,pow_zero];split <;> positivity) (mem_univ z)
  simpa [A,discountedAt,Tree.output,Tree.depth,hz,Lottery.mean] using le

theorem discount_ceiling (M : Model X Q Z) {h : ℝ} (p : 0≤h) (small : h≤1) :
    BddAbove (guaranteedDiscount M h) := by
  refine ⟨1,?_⟩;intro b mb;obtain ⟨P,pr⟩ := mb
  let x := Classical.choice (inferInstance : Nonempty X)
  exact (pr x).trans ((P.mono _ _ (fun r _ => by unfold discountedAt;split <;> simp [pow_le_one₀ p small] : ∀ r ∈ P.coins,discountedAt M h x (P.policy r) ≤ 1)).trans_eq (P.mean_const 1))

theorem catalogue_price (M : Model X Q Z) (t s : ℝ) (sp : 0≤s) :
    ∃ q ∈ stdSimplex ℝ {T : Tree Q Z // T∈catalogue Q Z (Fintype.card X)},∀ x,
      adversarialPrice M t s ≤ Histogram.atom (Histogram.coeff M Subtype.val) (Histogram.rates M Subtype.val t) q s x := by
  classical
  obtain ⟨L,_,_,_,_,eq,_,_,_,w,hw,cap⟩ := discounted_game_full M (Real.exp_nonneg (-s))
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr sp))
  refine ⟨w,hw,?_⟩;intro x
  unfold adversarialPrice;rw [←eq];apply (mul_le_mul_of_nonneg_left (cap x) (Real.exp_nonneg _)).trans_eq
  unfold Histogram.atom;rw [mul_sum];apply sum_congr rfl;intro j _
  unfold discountedAt Histogram.coeff Histogram.validity Histogram.rates Histogram.visits
  split
  · simp only [mul_one,←Real.exp_nat_mul];rw [show s*(t-(j.val.depth M.test x:ℝ))=s*t+((j.val.depth M.test x:ℝ)*(-s)) by ring,Real.exp_add];ring
  · simp

theorem positive_adversarial_exponent (M : Model X Q Z) (total : ∀x,∃z,M.valid x z=true)
    {t : ℝ} (tp : 0<t) :
    let H := sInf (adversarialPrice M t '' Set.Ici 0)
    ∃ C : ℝ,∃ e : ℕ,0<H ∧ 0<C ∧ ∀ n : ℕ,0<n →
      sSup (guaranteedBudget (copies M (Fin n)) ⌊t*n⌋₊) ≤ H^n ∧
      H^n ≤ C*(n+1:ℝ)^e*sSup (guaranteedBudget (copies M (Fin n)) ⌊t*n⌋₊) := by
  classical
  intro H
  let P := adversarialPrice M t '' Set.Ici 0
  have pne : P.Nonempty := ⟨_,⟨0,by simp,rfl⟩⟩
  have ub (s : ℝ) (sp : 0≤s) : (Fintype.card Z:ℝ)⁻¹ ≤ adversarialPrice M t s := by
    have le := le_csSup (discount_ceiling M (Real.exp_nonneg (-s)) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr sp)))
      (uniform_guess M total (Real.exp (-s)))
    exact le.trans (le_mul_of_one_le_left ((by positivity : 0≤(Fintype.card Z:ℝ)⁻¹).trans le) (Real.one_le_exp (mul_nonneg sp tp.le)))
  have low : (Fintype.card Z:ℝ)⁻¹ ≤ H := by
    apply le_csInf pne; rintro _ ⟨s,hs,rfl⟩;exact ub s hs
  have Hp : 0<H := (inv_pos.mpr (by exact_mod_cast Fintype.card_pos (α:=Z))).trans_le low
  have hb : BddBelow P := ⟨_,fun _ ⟨s,hs,h⟩ => h ▸ ub s hs⟩
  let R := {T : Tree Q Z // T∈catalogue Q Z (Fintype.card X)}
  letI : Nonempty R := ⟨⟨_,leaf_mem (Classical.choice ‹Nonempty Z›) _⟩⟩
  let A : R→Tree Q Z := Subtype.val
  let z x := Classical.choose (total x)
  let g (x : X) : Histogram.ok (Histogram.validity M A x) :=
    ⟨⟨Tree.leaf (z x),leaf_mem _ _⟩,Classical.choose_spec (total x)⟩
  let D := (univ:Finset (X×R)).sup (fun xj => Histogram.visits M A xj.1 xj.2)
  have bd (x : X) (j : R) : Histogram.visits M A x j≤D := le_sup (f:=fun xj : X×R => Histogram.visits M A xj.1 xj.2) (mem_univ (x,j))
  obtain ⟨C,e,cp,lower⟩ := Histogram.positive_budget_lower M A (Classical.choice ‹Nonempty Z›)
    g (fun _ => rfl) D bd tp Hp.le (fun s sp => by
      obtain ⟨w,hw,opt⟩ := catalogue_price M t s sp
      exact ⟨w,hw,fun x => (csInf_le hb ⟨s,sp,rfl⟩).trans (opt x)⟩)
  refine ⟨C,e,Hp,cp,?_⟩;intro n np;refine ⟨?_,lower n np⟩
  let V := sSup (guaranteedBudget (copies M (Fin n)) ⌊t*n⌋₊)
  have vp : 0≤V := le_csSup (budget_ceiling _ _) (budget_nonempty _ _)
  have nr : (0:ℝ)<n := Nat.cast_pos.mpr np
  have inv : 0≤(n:ℝ)⁻¹ := (inv_pos.mpr nr).le
  have root (a : ℝ) (an : 0≤a) : (a^n)^((n:ℝ)⁻¹:ℝ)=a := by rw [←Real.rpow_natCast,←Real.rpow_mul an,mul_inv_cancel₀ nr.ne',Real.rpow_one]
  have hs : V^((n:ℝ)⁻¹:ℝ) ≤ H := by
    apply le_csInf pne;rintro _ ⟨s,sp,rfl⟩
    have B := adversarial_budget_upper M tp.le sp n
    have non := Hp.le.trans (csInf_le hb (show adversarialPrice M t s∈P from ⟨s,sp,rfl⟩))
    exact (Real.rpow_le_rpow vp B inv).trans_eq (root _ non)
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg vp _) hs n
  rwa [←Real.rpow_natCast,←Real.rpow_mul vp,inv_mul_cancel₀ nr.ne',Real.rpow_one] at hpow

#print axioms positive_adversarial_exponent
end QueryDiscount
