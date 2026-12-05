import QueryAdversarialLimit
namespace QueryDiscount
open Finset Set
open scoped BigOperators
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]

noncomputable def jointPrice (M : Model X Q Z) (t : ℝ) (u : ℝ×(X→ℝ)) :=
  (catalogue Q Z (Fintype.card X)).sup' (cat_nonempty _) (fun T => ∑ x,
    (if M.valid x (T.output M.test x) then u.2 x else 0)*Real.exp (u.1*(t-T.depth M.test x)))

theorem joint_eq (M : Model X Q Z) (t s : ℝ) (μ : X→ℝ) (hp : ∀x,0≤μ x) :
    jointPrice M t (s,μ) = envelope (reweight M μ hp) univ t s := by
  simp only [jointPrice,envelope,tilted,accepted,reweight,card_univ]
  congr 1

theorem price_prior (M : Model X Q Z) (t s : ℝ) (sp : 0≤s) :
    (∀ μ∈stdSimplex ℝ X,adversarialPrice M t s ≤ jointPrice M t (s,μ)) ∧
    ∃ μ∈stdSimplex ℝ X,jointPrice M t (s,μ)=adversarialPrice M t s := by
  classical
  let h := Real.exp (-s)
  have p : 0≤h := Real.exp_nonneg _
  have small : h≤1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr sp)
  obtain ⟨L,A,w,wp,_,eq,ag,wn,hard⟩ := discounted_game M p small
  have bound (μ : X→ℝ) (hp : μ∈stdSimplex ℝ X) : adversarialPrice M t s ≤ jointPrice M t (s,μ) := by
    let N := reweight M μ hp.1
    have maxT (U : Finset X) (T : Tree Q Z) : score N h U T ≤ value N h U := by
      induction T generalizing U with
      | leaf z => exact score_le _ _ _ (leaf_mem _ _)
      | ask q T U ih jh => rw [score_ask];exact
          (mul_le_mul_of_nonneg_left (add_le_add (ih _) (jh _)) p).trans (value_split N p small _ q)
    rw [joint_eq M t s μ hp.1,envelope_formula]
    unfold adversarialPrice;rw [←eq];apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
    calc
      L = (∑x,μ x)*L := by rw [hp.2,one_mul]
      _ ≤ ∑x,μ x*A.mean (discountedAt M h x) := by
        rw [sum_mul];exact sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (ag x) (hp.1 x))
      _ = A.mean (score N h univ) := (aggregate_discount N h _ _).symm
      _ ≤ A.mean (fun _ => value N h univ) := A.mono _ _ (fun r _ => maxT _ _)
      _ = _ := A.mean_const _
  refine ⟨bound,w,⟨wp,wn⟩,le_antisymm ?_ (bound w ⟨wp,wn⟩)⟩
  rw [joint_eq M t s w wp,envelope_formula];unfold adversarialPrice;rw [←eq]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _);apply sup'_le _ _;exact fun T _ => hard T

theorem attained_joint_price (M : Model X Q Z) (total : ∀x,∃z,M.valid x z=true) {t : ℝ} (tp : 0≤t) :
    ∃ s ∈ Ici (0:ℝ), ∃ μ∈stdSimplex ℝ X,jointPrice M t (s,μ)=adversarialPrice M t s ∧
      ∀ r ∈ Ici (0:ℝ),∀ ν∈stdSimplex ℝ X,jointPrice M t (s,μ)≤jointPrice M t (r,ν) := by
  classical
  rcases tp.eq_or_lt with rfl|strict
  · obtain ⟨_,⟨s,sp,hit⟩,eq⟩ := adversarial_zero_price M total
    obtain ⟨low,μ,hμ,e⟩ := price_prior M 0 s sp
    refine ⟨s,sp,μ,hμ,e,?_⟩;intro r hr ν hν;rw [e,hit,eq]
    apply (csInf_le _ (show adversarialPrice M 0 r ∈ adversarialPrice M 0 '' Ici 0 from ⟨r,hr,rfl⟩)).trans
      ((price_prior M 0 r hr).1 ν hν)
    refine ⟨0,?_⟩;rintro _ ⟨u,hu,rfl⟩
    unfold adversarialPrice;apply mul_nonneg (Real.exp_nonneg _)
    exact (by positivity : 0≤(Fintype.card Z:ℝ)⁻¹).trans (le_csSup
      (discount_ceiling M (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hu))) (uniform_guess M total _))
  let a := (Fintype.card Z:ℝ)
  let K := (Real.log a+1)/t
  have a1 : 1≤a := by dsimp [a];exact_mod_cast Fintype.card_pos (α:=Z)
  have ap : 0<a := zero_lt_one.trans_le a1
  have kp : 0≤K := div_nonneg (by linarith [Real.log_nonneg a1]) strict.le
  let S := (Icc 0 K) ×ˢ stdSimplex ℝ X
  have compact : IsCompact S := isCompact_Icc.prod (isCompact_stdSimplex ℝ X)
  have simplex : (stdSimplex ℝ X).Nonempty := ⟨_,single_mem_stdSimplex ℝ (Classical.choice ‹Nonempty X›)⟩
  have ne : S.Nonempty := (Set.nonempty_Icc.mpr kp).prod simplex
  have cont : Continuous (jointPrice M t) := by
    apply Continuous.finset_sup'_apply;intro T _
    apply continuous_finsetSum;intro x _
    by_cases v : M.valid x (T.output M.test x)=true <;> simp [v] <;> fun_prop
  obtain ⟨⟨s,μ⟩,mem,opt⟩ := compact.exists_isMinOn ne cont.continuousOn
  have hs : s∈Icc 0 K := mem.1
  have hm : μ∈stdSimplex ℝ X := mem.2
  obtain ⟨lb,ν,hν,hit⟩ := price_prior M t s hs.1
  have e : jointPrice M t (s,μ)=adversarialPrice M t s :=
    le_antisymm ((opt (show (s,ν)∈S from ⟨hs,hν⟩)).trans_eq hit) (lb μ hm)
  refine ⟨s,hs.1,μ,hm,e,?_⟩;intro r hr q hq
  by_cases rk : r≤K
  · exact opt (show (r,q)∈S from ⟨⟨hr,rk⟩,hq⟩)
  obtain ⟨_,ρ,hρ,best0⟩ := price_prior M t 0 le_rfl
  have upper : jointPrice M t (s,μ) ≤ 1 := by
    apply (opt (show (0,ρ)∈S from ⟨⟨le_rfl,kp⟩,hρ⟩)).trans
    rw [best0];simp only [adversarialPrice,zero_mul,Real.exp_zero,one_mul,neg_zero]
    apply csSup_le ⟨_,uniform_guess M total 1⟩
    intro b hb;obtain ⟨P,pr⟩ := hb
    let x := Classical.choice ‹Nonempty X›
    apply (pr x).trans _;apply le_trans _ (le_of_eq (P.mean_const 1));apply P.mono
    intro _ _;unfold discountedAt;split <;> simp
  have lbw : a⁻¹ ≤ sSup (guaranteedDiscount M (Real.exp (-r))) :=
    le_csSup (discount_ceiling M (Real.exp_nonneg _) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hr))) (uniform_guess M total _)
  have rbig : Real.log a ≤ r*t := by have := (div_lt_iff₀ strict).mp (lt_of_not_ge rk);linarith
  have ex := Real.exp_le_exp.mpr rbig
  rw [Real.exp_log ap] at ex
  apply upper.trans ((le_trans _ (mul_le_mul_of_nonneg_left lbw (Real.exp_nonneg _))).trans ((price_prior M t r hr).1 q hq))
  simpa [ap.ne'] using mul_le_mul_of_nonneg_right ex (inv_nonneg.mpr ap.le)

open Filter
open scoped Topology
theorem iid_adversarial_witness (M : Model X Q Z) (total : ∀x,∃z,M.valid x z=true) {t : ℝ} (tp : 0≤t) :
    ∃ s ∈ Ici (0:ℝ),∃ μ : X→ℝ,∃ hp : ∀x,0≤μ x,(∑x,μ x)=1 ∧
      (∀ r ∈ Ici (0:ℝ),adversarialPrice M t s≤adversarialPrice M t r) ∧
      Tendsto (fun n : ℕ => Real.log (bestSuccess (reweight M μ hp) t n)/(n:ℝ)) atTop
        (𝓝 (Real.log (adversarialPrice M t s))) ∧
      Tendsto (fun n : ℕ => Real.log (sSup (guaranteedBudget (copies M (Fin n)) ⌊t*n⌋₊))/(n:ℝ))
        atTop (𝓝 (Real.log (adversarialPrice M t s))) := by
  obtain ⟨s,sp,μ,hm,hit,opt⟩ := attained_joint_price M total tp
  let N := reweight M μ hm.1
  have sm (r : ℝ) (rp : 0≤r) : adversarialPrice M t s≤adversarialPrice M t r := by
    obtain ⟨_,q,hq,e⟩ := price_prior M t r rp
    exact hit.symm.trans_le ((opt r rp q hq).trans_eq e)
  have attained : adversarialPrice M t s=sInf (adversarialPrice M t '' Ici 0) := by
    have mem : adversarialPrice M t s∈adversarialPrice M t '' Ici 0 := ⟨s,sp,rfl⟩
    have bound : ∀x∈(adversarialPrice M t '' Ici 0),adversarialPrice M t s≤x :=
      fun x ⟨r,rp,e⟩ => e ▸ sm r rp
    exact le_antisymm (le_csInf ⟨_,mem⟩ bound) (csInf_le ⟨_,bound⟩ mem)
  refine ⟨s,sp,μ,hm.1,hm.2,sm,?_,?_⟩
  · obtain ⟨r,rp,low,limit⟩ := reliability N hm.2 total tp
    have e : envelope N univ t r=adversarialPrice M t s := by
      rw [←hit,joint_eq M t s μ hm.1]
      exact le_antisymm (low s sp) (by simpa only [joint_eq M t s μ hm.1,joint_eq M t r μ hm.1] using opt r rp μ hm)
    simpa only [e] using limit
  · rw [attained]
    exact (adversarial_exponent M total tp).2

#print axioms attained_joint_price
#print axioms iid_adversarial_witness
end QueryDiscount
