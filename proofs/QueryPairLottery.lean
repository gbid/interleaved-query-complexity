import QueryPairGap
namespace QueryDiscount.PairCertificate
open Finset
open scoped BigOperators
noncomputable section

def wrong {m : ℕ} (T : Tree (Fin m×Ask) (Fin m→Out)) (x : Fin m→Atom) : ℝ :=
  if T.output (copies model (Fin m)).test x=(fun i => answer (x i)) then 0 else 1

theorem error_eq {m : ℕ} (T : Tree (Fin m×Ask) (Fin m→Out)) :
    1-successMass (copies model (Fin m)) (blocks univ m) T =
      ∑x : Fin m→Atom,(∏i,model.mass (x i))*wrong T x := by
  classical
  have nrm : ∑x : Fin m→Atom,(∏i,model.mass (x i))=1 := by
    have H := prod_univ_sum (fun _ : Fin m => (univ:Finset Atom)) (fun (_ : Fin m) (x : Atom) => model.mass x)
    simpa [initial_law.2.1] using H.symm
  rw [←nrm,successMass,blocks];simp only [Fintype.piFinset_univ]
  rw [←sum_sub_distrib];apply sum_congr rfl;intro x _
  by_cases h : T.output (copies model (Fin m)).test x=fun i => answer (x i)
  · have good : (copies model (Fin m)).valid x (T.output (copies model (Fin m)).test x)=true := by
      rw [h];simp [copies,model]
    unfold accepted;rw [if_pos good]
    simp only [wrong,h,ite_true,mul_zero]
    exact sub_self _
  · have ng : (copies model (Fin m)).valid x (T.output (copies model (Fin m)).test x)=false := by
      have ex : ∃i,(T.output (copies model (Fin m)).test x) i≠answer (x i) := by
        by_contra! H;exact h (funext H)
      obtain ⟨i,hi⟩ := ex
      simp [copies,model];use i;exact Ne.symm hi
    simp [accepted,ng,wrong,h]

/-- Every capped finite private-coin lottery has a raw word of two physical
coordinates per block on which its actual all-output error exceeds the bound. -/
theorem hard_word : ∃a>0,∃l>0,∀m b : ℕ, (b:ℝ)≤(397241/100000)*m →
    ∀A : Lottery (Fin m×Ask) (Fin m→Out),
      (∀i∈A.coins,∀x,(A.policy i).depth (copies model (Fin m)).test x≤b) →
      ∃x : Fin m→Atom,
        (319/40000:ℝ)*Real.exp (-(9761/100000)*m)*
          (1-Real.exp (-a*(m/100000))-Real.exp (-l*(m/1000000))) ≤ A.mean (fun T => wrong T x) := by
  classical
  obtain ⟨a,ap,l,lp,H⟩ := finite_gap
  refine ⟨a,ap,l,lp,?_⟩
  intro m b budget A cap
  let L : ℝ := (319/40000:ℝ)*Real.exp (-(9761/100000)*m)*
    (1-Real.exp (-a*(m/100000))-Real.exp (-l*(m/1000000)))
  let mu (x : Fin m→Atom) := ∏i,model.mass (x i)
  have nrm : ∑x,mu x=1 := by
    have h := prod_univ_sum (fun _ : Fin m => (univ:Finset Atom)) (fun (_ : Fin m) (x : Atom) => model.mass x)
    simpa [mu,initial_law.2.1] using h.symm
  have lo : L≤A.mean (fun T => ∑x,mu x*wrong T x) := by
    rw [←A.mean_const L]
    apply A.mono;intro i hi
    exact (H m b budget _ (cap i hi)).trans_eq (error_eq _)
  have eq : A.mean (fun T => ∑x,mu x*wrong T x)=∑x,mu x*A.mean (fun T => wrong T x) := by
    unfold Lottery.mean
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl;intro x _;apply sum_congr rfl;intro i _;ring
  obtain ⟨x,hx,maxeq⟩:= (univ:Finset (Fin m→Atom)).exists_mem_eq_sup' univ_nonempty (fun x => A.mean (fun T => wrong T x))
  refine ⟨x,(lo.trans_eq eq).trans ?_⟩
  calc
    _ ≤ ∑y,mu y*A.mean (fun T => wrong T x) := by
      apply sum_le_sum;intro y _
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun i _ => model.nonneg _))
      rw [←maxeq];exact le_sup' (fun y : Fin m→Atom => A.mean (fun T => wrong T y)) (mem_univ y)
    _ = _ := by rw [←sum_mul,nrm,one_mul]
#print axioms hard_word
end
end QueryDiscount.PairCertificate
