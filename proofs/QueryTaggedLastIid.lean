import QueryTaggedLastRisk
namespace QueryDiscount.Missing
open Finset Cert
open scoped BigOperators
noncomputable def rate (n : ℕ) : ℝ := (2*n+1)/((n:ℝ)+1)
theorem rate_non (n) : 0≤rate n := by unfold rate;positivity
theorem rate_budget (n) : rate n*(n+1:ℕ)=(2*n+1:ℕ) := by
  unfold rate;push_cast;exact div_mul_cancel₀ _ (by positivity)
noncomputable def bayes (p : Law X) (n) := iidErr model p (rate n) (n+1)
def wt {n} (p : Law X) (x : Word n) := ∏i,p.p (x i)
noncomputable def avg {n} (p : Law X) (T : Run n) := ∑x,wt p x*loss T x
theorem avg_eq {n} (p : Law X) (T : Run n) : avg p T=1-successMass (copies (LModel model p) (Fin n)) (blocks univ n) T := by
  let L := copies (LModel model p) (Fin n)
  have eq (x : Word n) : loss T x=1-successAt L x T := loss_eq T x
  have mass : (∑x : Word n,wt p x)=1 := by unfold wt;rw [←Fintype.prod_sum];simp [p.norm]
  unfold avg;simp_rw [eq,mul_sub,mul_one,sum_sub_distrib,mass];congr 1
  simp only [successMass,blocks,Fintype.piFinset_univ]
  apply sum_congr rfl;intro x _;unfold successAt accepted;split <;> simp [wt,L,copies,LModel,reweight]
theorem achieves {n} (p : Law X) (T : Run (n+1)) (cap : ∀x,T.depth probe x≤2*n+1) : bayes p n≤avg p T := by
  let M := LModel model p
  let L := copies M (Fin (n+1))
  have mem : successMass L (blocks univ (n+1)) T∈achievable M (rate n) (n+1) := by
    refine ⟨T,fun x => ?_,rfl⟩;rw [rate_budget];exact_mod_cast cap x
  rw [avg_eq];exact sub_le_sub_left (le_csSup (upper_one M p.norm _ _) mem) 1
theorem all_bound {n} (p : Law X) {v : ℝ} (h : ∀T : Run (n+1),(∀x,T.depth probe x≤2*n+1) → v≤avg p T) :
    v≤bayes p n := by
  let M := LModel model p
  suffices hi : bestSuccess M (rate n) (n+1)≤1-v by change _≤1-bestSuccess M _ _;linarith
  apply csSup_le (achieved_nonempty M none (rate_non _) _)
  rintro s ⟨T,cap,rfl⟩
  have lb := h T (fun x => by have h := cap x;rw [rate_budget] at h;exact_mod_cast h)
  rw [avg_eq] at lb;linarith
def tagMass (p : Law X) (t : Bool) := ∑d,p.p (t,d)
theorem tag_sum (p : Law X) : tagMass p false+tagMass p true=1 := by
  have h := p.norm
  change (∑z : Bool×Bool,p.p z)=1 at h;simpa [Fintype.sum_prod_type,Fintype.sum_bool,tagMass,add_comm] using h
theorem tag_profile {n} (p : Law X) (v : Fin n→Bool) :
    (∑x : Word n,wt p x*(if ∀i,(x i).1=v i then 1 else 0))=∏i,tagMass p (v i) := by
  let w (i : Fin n) (x : X) := if x.1=v i then p.p x else 0
  have term (x : Word n) : wt p x*(if ∀i,(x i).1=v i then 1 else 0)=∏i,w i (x i) := by
    simp only [w,Fintype.prod_ite_zero];split <;> simp [wt]
  simp_rw [term];rw [←Fintype.prod_sum];apply prod_congr rfl;intro i _
  cases e : v i <;> simp [w,e,tagMass,Fintype.sum_prod_type,Fintype.sum_bool]
noncomputable def envelope (s : ℝ) (n : ℕ) := min ((1-s)^(n+1)/2) (s*(1-s)^n)
theorem iid_upper (p : Law X) (n) : bayes p n≤envelope (tagMass p true) n := by
  let r := tagMass p false
  let c := tagMass p true
  let j : Fin (n+1) := 0
  have rc : r=1-c := by linarith [tag_sum p]
  have z (a : Option Bool) := achieves p (plan j a) (plan_cap j a)
  have together : avg p (plan j (some true))+avg p (plan j (some false))=r^(n+1) := by
    unfold avg;rw [←sum_add_distrib]
    have point (x : Word (n+1)) : loss (plan j (some true)) x+loss (plan j (some false)) x=(if rare x then 1 else 0) := by
      simpa only [Fintype.sum_bool,add_comm] using a_pair j x
    simp_rw [←mul_add,point]
    exact (tag_profile p (fun _ : Fin (n+1) => false)).trans (by simp [r])
  have single : avg p (plan j none)=c*r^n := by
    have equiv (x : Word (n+1)) : lone j x↔∀i,(x i).1=decide (i=j) := by
      constructor
      · rintro ⟨hj,oth⟩ i;by_cases eq : i=j
        · simpa [eq] using hj
        · simpa [eq] using oth i eq
      · intro h;exact ⟨by simpa using h j,fun i hi => by simpa [hi] using h i⟩
    unfold avg;simp only [b_loss,equiv];rw [tag_profile,Fin.prod_univ_succAbove _ j]
    simp [r,c,Fin.succAbove_ne]
  apply le_min
  · rw [←rc,←together];linarith [z (some true),z (some false)]
  · rw [←rc,←single];exact z none
#print axioms iid_upper
end QueryDiscount.Missing
