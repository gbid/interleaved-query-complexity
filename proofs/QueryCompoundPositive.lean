import QueryCompoundRate
import QueryDeadlineCritical
namespace QueryDiscount.Positive
open Finset Cert Faces
open scoped BigOperators
abbrev X := Option Bool
noncomputable def sym : X→ℝ := fun x => if x.isSome then 1/4 else 1/2
noncomputable def side (s : Bool) : X→ℝ := fun x => if x=none then 6/16 else if x=some s then 9/16 else 1/16
def test (q : Bool) (x : X) := decide (x=some q)
noncomputable def M : Model X Bool Bool :=
  ⟨sym,fun x => by cases x <;> norm_num [sym],test,fun x z => decide (x.isSome=z)⟩
theorem norm : ∑x,M.mass x=1 := by norm_num [M,sym,Fintype.sum_option,Fintype.sum_bool]
noncomputable def word {n} (p : X→ℝ) (x : Fin n→X) := ∏i,p (x i)
noncomputable def risk {n} (p : X→ℝ) (T : Solver n) :=
  ∑x : Fin n→X,word p x * (if T.output rawProbe x=fun i => (x i).isSome then 0 else 1)
theorem threequarter : (3:ℝ)/4≤C M 1 1 := by
  let S := fun _ : Fin 1 => (univ:Finset X)
  change _≤Cert.value M (0+1) S
  apply floor_value M 0 S
  · have g : ¬good M S := by
      intro h;obtain ⟨z,hz⟩ := h 0
      have a := hz none (by simp [S]);have b := hz (some true) (by simp [S])
      cases z <;> simp [M] at *
    rw [stop,if_neg g];norm_num [mass,localMass,S,M,sym]
  · rintro ⟨i,j⟩
    have e : i=0 := Subsingleton.elim _ _
    subst i
    have g : ¬good M (next M S (0,j) false) := by
      intro h;obtain ⟨z,hz⟩ := h 0
      have a := hz none (by simp [next,S,M,test])
      have b := hz (some (!j)) (by cases j <;> simp [next,S,M,test])
      cases z <;> simp [M] at *
    have am : mass M (next M S (0,j) false)=3/4 := by
      cases j <;> norm_num [mass,localMass,S,next,M,sym,test,Fintype.sum_option,Fintype.sum_bool,Finset.sum_filter]
    have z := (bounds M 0 (next M S (0,j) true)).1
    change 0≤stop M (next M S (0,j) true) at z
    change _≤stop M (next M S (0,j) true)+stop M (next M S (0,j) false)
    have eq : stop M (next M S (0,j) false)=3/4 := by simp [stop,g,am]
    rw [eq];linarith

theorem physical_risk {n} (T : Solver n) :
    loss M (fun _ : Fin n => (univ:Finset X)) T = risk sym T := by
  unfold loss mass localMass score risk word
  rw [prod_univ_sum,←sum_sub_distrib]
  simp only [Fintype.piFinset_univ]
  apply sum_congr rfl;intro x _
  by_cases h : T.output rawProbe x=fun i => (x i).isSome
  · have old := h
    unfold rawProbe at h
    simp [M,copies,test,h,old]
  · have ne : ¬∀i,(x i).isSome=T.output rawProbe x i := fun z => h (funext (fun i => (z i).symm))
    have old := h
    unfold rawProbe at ne h
    simp [M,copies,test,ne,h,old]

theorem sym_lower {n b} (T : Solver n) (cap : ∀x,T.depth rawProbe x≤b) (bn : b<2*n) :
    (1/4:ℝ)*(3/4)^n≤risk sym T := by
  let S := fun _ : Fin n => (univ:Finset X)
  have f : ∀x,(1/4:ℝ)≤M.mass x := by intro x;cases x <;> norm_num [M,sym]
  have L := physical_bound M (by norm_num : (0:ℝ)≤1/4) f norm T b S (fun x _ => cap x)
  rw [physical_risk] at L
  have C1 := Deadline.last_probe M norm 1 n b (by omega)
  change 1/4 * C M n b≤_ at L
  exact (mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by norm_num) threequarter _).trans C1) (by norm_num)).trans L

theorem word_mix {n} (x : Fin n→X) :
    2*((3/4:ℝ)^n*word sym x) ≤ word (side false) x+word (side true) x := by
  have loc (v : X) : (3/4*sym v)^2=side false v*side true v := by
    cases v with
    | none => norm_num [sym,side]
    | some a => cases a <;> norm_num [sym,side]
  have sq : ((3/4:ℝ)^n*word sym x)^2=word (side false) x*word (side true) x := by
    calc
      _ = (∏i,3/4*sym (x i))^2 := by simp [prod_mul_distrib,word,div_pow]
      _ = _ := by rw [←prod_pow];simp_rw [loc];simp [word,prod_mul_distrib]
  have nn (s) : 0≤word (side s) x := by apply prod_nonneg;intro i _;unfold side;split <;> norm_num <;> split <;> norm_num
  nlinarith [sq_nonneg (word (side false) x-word (side true) x),nn false,nn true]

theorem mixed_tree {n b} (T : Solver n) (cap : ∀x,T.depth rawProbe x≤b) (bn : b<2*n) :
    2*((1/4:ℝ)*(9/16)^n)≤risk (side false) T+risk (side true) T := by
  have cmp : 2*((3/4:ℝ)^n*risk sym T) ≤ risk (side false) T+risk (side true) T := by
    unfold risk
    simp_rw [mul_sum]
    rw [←sum_add_distrib]
    apply sum_le_sum;intro x _
    split <;> simp [word_mix]
  have l := mul_le_mul_of_nonneg_left (sym_lower T cap bn) (by positivity : 0≤(3/4:ℝ)^n)
  have pw : (9/16:ℝ)^n=(3/4)^n*(3/4)^n := by rw [←mul_pow];norm_num
  rw [pw];nlinarith

theorem common_lower {n b} (A : Lottery (Queries n) (Data n))
    (cap : ∀i∈A.coins,∀x,(A.policy i).depth rawProbe x≤b) (bn : b<2*n) :
    (1/4:ℝ)*(9/16)^n≤max (A.mean (risk (side false))) (A.mean (risk (side true))) := by
  have H := A.mono (fun _ => 2*((1/4:ℝ)*(9/16)^n)) (fun T => risk (side false) T+risk (side true) T)
    (fun i hi => mixed_tree _ (cap i hi) bn)
  rw [A.mean_const] at H
  have L : 2*((1/4:ℝ)*(9/16)^n)≤A.mean (risk (side false))+A.mean (risk (side true)) := by simpa [Lottery.mean,mul_add,sum_add_distrib] using H
  linarith [le_max_left (A.mean (risk (side false))) (A.mean (risk (side true))),le_max_right (A.mean (risk (side false))) (A.mean (risk (side true)))]

#print axioms common_lower
end QueryDiscount.Positive
