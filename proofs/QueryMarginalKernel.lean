import QueryIidEnvelope
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace QueryDiscount.MarginalKernel
open Finset
open scoped BigOperators
noncomputable section
variable {I X : Type} [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

def hit (x y : X) : ℝ := if x=y then 1 else 0
def center (p : X→ℝ) (x y : X) := hit x y/p y-1
def mass (p : X→ℝ) (x : I→X) := ∏i,p (x i)
def cylinder (S : Finset I) (w x : I→X) := ∏i∈S,hit (x i) (w i)
def feature (p : X→ℝ) (J : Finset I) (x y : I→X) := ∏i∈J,center p (x i) (y i)
def marginal (p : X→ℝ) (S : Finset I) (w : I→X) := ∏i∈S,p (w i)
def small (k : ℕ) : Finset (Finset I) := univ.filter (fun J => J.card≤k)
def kernel (p : X→ℝ) (k : ℕ) (x y : I→X) := ∑J∈small k,feature p J x y

theorem masked (S : Finset I) (f : I→ℝ) :
    (∏i,if i∈S then f i else 1)=∏i∈S,f i := by
  rw [←prod_filter];simp

theorem centered (p : X→ℝ) (pn : ∑x,p x=1) (pp : ∀x,0<p x) (y : X) :
    (∑x,p x*center p x y)=0 := by
  simp only [center,mul_sub,mul_one,sum_sub_distrib,pn,mul_div_assoc',←sum_div,hit,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,ite_true,div_self (pp y).ne',sub_self]

theorem row (p : X→ℝ) (pn : ∑x,p x=1) (pp : ∀x,0<p x) (S J : Finset I)
    (w y : I→X) (i : I) :
    (∑v,p v*(if i∈S then hit v (w i) else 1)*(if i∈J then center p v (y i) else 1))=
      (if i∈S then p (w i) else 1)*(if i∈J then (if i∈S then center p (w i) (y i) else 0) else 1) := by
  by_cases a : i∈S <;> by_cases b : i∈J <;>
    simp [a,b,hit,mul_ite,ite_mul,centered,pn,pp]

theorem term (p : X→ℝ) (pn : ∑x,p x=1) (pp : ∀x,0<p x) (S J : Finset I) (w y : I→X) :
    (∑x : I→X,mass p x*cylinder S w x*feature p J x y)=
      if J⊆S then marginal p S w*feature p J w y else 0 := by
  let f (i : I) (v : X) := p v*(if i∈S then hit v (w i) else 1)*(if i∈J then center p v (y i) else 1)
  have change (x : I→X) : mass p x*cylinder S w x*feature p J x y=∏i,f i (x i) := by
    simp only [f,prod_mul_distrib,masked,mass,cylinder,feature]
  simp_rw [change];rw [←Fintype.prod_sum f]
  simp only [f,row p pn pp,prod_mul_distrib,masked]
  by_cases h : J⊆S
  · rw [if_pos h];congr 1
    apply prod_congr rfl;intro i hi;rw [if_pos (h hi)]
  · rw [if_neg h];obtain ⟨i,hi,miss⟩:= not_subset.mp h
    rw [prod_eq_zero hi (if_neg miss),mul_zero]

theorem reproduce (p : X→ℝ) (pn : ∑x,p x=1) (pp : ∀x,0<p x) (k : ℕ)
    (S : Finset I) (sk : S.card≤k) (w y : I→X) :
    (∑x : I→X,mass p x*cylinder S w x*kernel p k x y)=cylinder S w y := by
  unfold kernel;simp_rw [mul_sum];rw [sum_comm]
  simp_rw [term p pn pp]
  rw [←sum_filter]
  have sub : (small k).filter (fun J : Finset I => J⊆S)=S.powerset := by
    ext J;simp only [mem_filter,small,mem_univ,true_and,mem_powerset]
    exact ⟨And.right,fun h => ⟨(card_le_card h).trans sk,h⟩⟩
  rw [sub,←mul_sum]
  change marginal p S w*(∑J∈S.powerset,∏i∈J,center p (w i) (y i))=_
  rw [←prod_add_one];unfold marginal cylinder
  rw [←prod_mul_distrib];apply prod_congr rfl;intro i _
  by_cases h : w i=y i
  · simp [center,hit,h,(pp _).ne']
  · simp [center,hit,h,Ne.symm h]

#print axioms reproduce
end
end QueryDiscount.MarginalKernel
