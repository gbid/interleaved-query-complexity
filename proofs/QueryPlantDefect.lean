import QueryPlantPermutation
import QueryReliabilityGame
namespace QueryDiscount.Plant
open Finset
open scoped BigOperators
abbrev Q := Bool×Bool
abbrev X := Q→Bool
abbrev J (n : ℕ) := Fin n×Bool
abbrev P (n : ℕ) := Fin n×Q
def grp {n} (q : P n) : J n := (q.1,q.2.1)
def bit {n} (q : P n) := q.2.2
def answer (x : X) := (x (false,false) || x (false,true)) && (x (true,false) || x (true,true))
def test (q : Q) (x : X) := x q
noncomputable def model : Model X Q Bool := ⟨fun _ => 1/16,fun _ => by norm_num,test,fun x z => decide (z=answer x)⟩
def variant {n} (u : Cube (J n)) (k : Option (J n)) (i : Fin n) (q : Q) :=
  if k=some (i,q.1) then false else positive (i,q.1) q.2 u
theorem answer_critical {n} (u : Cube (J n)) (i : Fin n) : answer (variant u none i)=true := by
  cases a : u (i,false) <;> cases b : u (i,true) <;> simp [answer,variant,positive,a,b]
theorem answer_erased {n} (u : Cube (J n)) (j : J n) : answer (variant u (some j) j.1)=false := by
  rcases j with ⟨i,b⟩;cases b <;> simp [answer,variant]
theorem erase_replay {n} (T : Tree (P n) (Fin n→Bool)) (u : Cube (J n)) (j : J n)
    (miss : j∉hits grp bit T u) :
    T.output (copies model (Fin n)).test (variant u (some j))=
    T.output (copies model (Fin n)).test (variant u none) := by
  induction T with
  | leaf => rfl
  | ask q a b ia ib =>
    have root : (copies model (Fin n)).test q (variant u none)=positive (grp q) (bit q) u := rfl
    cases z : positive (grp q) (bit q) u with
    | false =>
      have br : (copies model (Fin n)).test q (variant u (some j))=false := by
        change (if some j=some (grp q) then false else positive (grp q) (bit q) u)=false
        split <;> simp [z]
      simp only [hits,z,Bool.false_eq_true,ite_false] at miss
      simpa only [Tree.output,root,z,br,Bool.false_eq_true,ite_false] using ib miss
    | true =>
      simp only [hits,z,ite_true,mem_insert,not_or] at miss
      have br : (copies model (Fin n)).test q (variant u (some j))=true := by
        change (if some j=some (grp q) then false else positive (grp q) (bit q) u)=true
        simp [miss.1,z]
      simpa only [Tree.output,root,z,br,ite_true] using ia miss.2
def charge {n} (u : Cube (J n)) := ∑k,(1+(u k).toNat)
noncomputable def tail (n b : ℕ) := (∑u : Cube (J n),if b<charge u then (1:ℝ) else 0)/(Fintype.card (Cube (J n)):ℝ)
theorem plant_depth {n} (T : Tree (P n) (Fin n→Bool)) (u : Cube (J n)) :
    T.depth (fun q v => positive (grp q) (bit q) v) u=T.depth (copies model (Fin n)).test (variant u none) := by
  induction T with
  | leaf => rfl
  | ask q a b ia ib => change (if positive (grp q) (bit q) u then _ else _)+1=(if positive (grp q) (bit q) u then _ else _)+1;split <;> simp_all
theorem defect_cover {n b} (T : Tree (P n) (Fin n→Bool))
    (cap : ∀x,T.depth (copies model (Fin n)).test x≤b) (u : Cube (J n)) :
    let v := (encode grp bit T ∅).perm u
    (if b<charge u then (1:ℝ) else 0)≤∑k : Option (J n),(1-successAt (copies model (Fin n)) (variant v k) T) := by
  classical
  intro v
  let L := copies model (Fin n)
  have nn (k : Option (J n)) : 0≤1-successAt L (variant v k) T := by unfold successAt;split <;> norm_num
  by_cases h : b<charge u
  · rw [if_pos h]
    have missing : ∃j,j∉hits grp bit T v := by
      by_contra! no
      have bd := cover_depth grp bit T ∅ ∅ u (fun j => Or.inr (no j))
      have actual : (T.depth (fun q v => positive (grp q) (bit q) v) v) = T.depth L.test (variant v none) := by
        exact plant_depth T v
      rw [actual] at bd;simp [remaining] at bd
      exact h.not_ge ((show charge u≤T.depth L.test (variant v none) from bd).trans (cap _))
    obtain ⟨j,miss⟩ := missing
    have same := erase_replay T v j miss
    have bad : ∃k : Option (J n),successAt L (variant v k) T=0 := by
      by_cases good : L.valid (variant v none) (T.output L.test (variant v none))=true
      · have trueat : T.output L.test (variant v none) j.1=true := by
          have valid : ∀i,model.valid (variant v none i) (T.output L.test (variant v none) i)=true := by
            simpa only [L,copies,decide_eq_true_eq] using good
          simpa [model,answer_critical] using valid j.1
        refine ⟨some j,?_⟩
        have inv : ¬∀i,model.valid (variant v (some j) i) (T.output L.test (variant v (some j)) i)=true := by
          intro all;have atj := all j.1;rw [show T.output L.test (variant v (some j))=T.output L.test (variant v none) from same,trueat] at atj
          simpa [model,answer_erased] using atj
        have fail : L.valid (variant v (some j)) (T.output L.test (variant v (some j)))=false := by
          simpa only [L,copies,decide_eq_false_iff_not] using inv
        simp [successAt,fail]
      · exact ⟨none,by simp [successAt,good]⟩
    obtain ⟨k,zero⟩ := bad
    simpa [zero] using (single_le_sum (f:=fun k => 1-successAt L (variant v k) T) (fun k _ => nn k) (mem_univ k))
  · rw [if_neg h];exact sum_nonneg (fun k _ => nn k)
theorem plant_lower (n b : ℕ) :
    tail n b ≤ (1+2*n:ℕ)*Cert.err (copies model (Fin n)) b := by
  classical
  let L := copies model (Fin n)
  let d := (Fintype.card (Cube (J n)):ℝ)
  let h (x : Fin n→X) (T : Tree (P n) (Fin n→Bool)) := 1-successAt L x T
  have dp : 0<d := Nat.cast_pos.mpr Fintype.card_pos
  have games {w : ℝ} (mem : w∈guaranteedBudget L b) : tail n b≤(1+2*n:ℕ)*(1-w) := by
    obtain ⟨A,cap,good⟩ := mem
    let loss (T : Tree (P n) (Fin n→Bool)) := ∑u : Cube (J n),∑k : Option (J n),h (variant u k) T
    have bound (T : Tree (P n) (Fin n→Bool)) (fit : ∀x,T.depth L.test x≤b) :
        tail n b*d≤loss T := by
      have H := sum_le_sum (s:=univ) (fun u _ => defect_cover T fit u)
      rw [show (∑u : Cube (J n),∑k : Option (J n),(1-successAt L (variant ((encode grp bit T ∅).perm u) k) T))=loss T from
        Equiv.sum_comp (encode grp bit T ∅).perm (fun u => ∑k : Option (J n),h (variant u k) T)] at H
      simpa [tail,d,dp.ne'] using H
    have g := A.mono (fun _ => tail n b*d) loss (fun r hr => bound (A.policy r) (cap r hr))
    rw [A.mean_const] at g
    have risk (x) : A.mean (h x)≤1-w := by
      have eq : A.mean (h x)=1-A.mean (successAt L x) := by
        simp [Lottery.mean,h,mul_sub,sum_sub_distrib,A.normalized]
      rw [eq];linarith [good x]
    have sum : A.mean loss=∑u : Cube (J n),∑k : Option (J n),A.mean (h (variant u k)) := by
      unfold Lottery.mean loss
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl;intro u _;rw [sum_comm]
    rw [sum] at g
    have U := g.trans (sum_le_sum (fun u _ => sum_le_sum (fun k _ => risk (variant u k))))
    have total : (∑_u : Cube (J n),∑_k : Option (J n),(1-w))=d*((1+2*n:ℕ)*(1-w)) := by
      simp [d,J,Fintype.card_prod];ring
    rw [total,mul_comm (tail n b)] at U
    exact (le_of_mul_le_mul_left U dp)
  have kp : 0<((1+2*n:ℕ):ℝ) := by positivity
  have ub : sSup (guaranteedBudget L b)≤1-tail n b/((1+2*n:ℕ):ℝ) := by
    apply csSup_le ⟨_,budget_nonempty _ _⟩
    intro w hw;have h : tail n b/((1+2*n:ℕ):ℝ)≤1-w := (div_le_iff₀ kp).mpr (by simpa only [mul_comm (1-w)] using games hw)
    linarith
  change _≤_* (1-sSup (guaranteedBudget L b))
  have g : tail n b/((1+2*n:ℕ):ℝ)≤1-sSup (guaranteedBudget L b) := by linarith
  simpa only [mul_comm (1-sSup (guaranteedBudget L b))] using (div_le_iff₀ kp).mp g
#print axioms plant_lower
end QueryDiscount.Plant
