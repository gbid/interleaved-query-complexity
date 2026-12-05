import QueryPriorNet
namespace QueryDiscount.Compound
open Finset Cert
open scoped BigOperators
abbrev X := Bool×Bool
abbrev Z := Option Bool
abbrev W := X×X
abbrev O := Z×Z
abbrev Q := Bool×Bool
abbrev Policy := Q×O×O
def label (x : X) : Z := if x.1=x.2 then none else some x.1
def test (q : Q) (w : W) : Bool :=
  let x := if q.1 then w.1 else w.2
  if q.2 then x.1 else x.2
def pred (d : Policy) (w : W) : O := if test d.1 w then d.2.1 else d.2.2
def hit (d : Policy) (w : W) : ℕ := if pred d w=(label w.1,label w.2) then 1 else 0
def tree (d : Policy) : Tree Q O := .ask d.1 (.leaf d.2.1) (.leaf d.2.2)
theorem realize (d : Policy) (w : W) : (tree d).depth test w=1 ∧ (tree d).output test w=pred d w := by cases h : test d.1 w <;> simp [tree,Tree.depth,Tree.output,pred,h]
theorem normal (T : Tree Q O) (cap : ∀w,T.depth test w≤1) :
    ∃d : Policy,∀w,T.output test w=pred d w := by
  let fallback : O := (none,none)
  cases T with
  | leaf z => exact ⟨((false,false),z,z),by intro w;simp [Tree.output,pred]⟩
  | ask q a b =>
    let readLeaf : Tree Q O→O := fun E => match E with | .leaf z => z | .ask _ _ _ => fallback
    refine ⟨(q,readLeaf a,readLeaf b),?_⟩
    intro w
    have d := cap w
    cases e : test q w with
    | false =>
      cases b with
      | leaf z => simp [Tree.output,pred,e,readLeaf]
      | ask u l r => simp only [Tree.depth,e,Bool.false_eq_true,ite_false] at d;omega
    | true =>
      cases a with
      | leaf z => simp [Tree.output,pred,e,readLeaf]
      | ask u l r => simp only [Tree.depth,e,ite_true] at d;omega
def ordinary (x : X) : Bool := x.1==x.2
def oneWeight (x : X) : ℕ := if ordinary x then 1 else 2
def count (k : W→ℕ) (d : Policy) := ∑w,k w*hit d w
def all (d : Policy) := count (fun _ => 1) d
def off (d : Policy) := count (fun w => if !ordinary w.1 && !ordinary w.2 then 1 else 0) d
def crossing (d : Policy) := count (fun w => oneWeight w.1*oneWeight w.2) d
def universal (coin : Fin 5×Bool×Fin 4) : Policy :=
  let side := coin.2.1
  let other : Z := if coin.2.2<2 then none else some (decide (coin.2.2=2))
  let a (b : Bool) : O := if side then (some b,other) else (other,some b)
  if coin.1=0 then ((side,true),(none,none),(none,none)) else ((side,true),a true,a false)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem finite_audit : (∀d : Policy,off d+all d≤4 ∧ crossing d≤8) ∧
    (∀w : W,8≤∑c : Fin 5×Bool×Fin 4,hit (universal c) w) := by decide
noncomputable def score (p : Law X) (d : Policy) := ∑w : W,p.p w.1*p.p w.2*(hit d w:ℝ)
def basic (useCommon : Bool) (z : Z) : Policy :=
  let guess (v:Bool) : O := (if useCommon then none else some v,z)
  ((true,true),guess true,guess false)
noncomputable def labelMass (p : Law X) (z : Z) := ∑x : X,if label x=z then p.p x else 0
noncomputable def classMass (p : Law X) (c : Bool) := ∑x : X,if ordinary x=c then p.p x else 0
theorem local_all (p : Law X) : labelMass p none=classMass p true ∧
    labelMass p (some true)+labelMass p (some false)=classMass p false ∧ classMass p true+classMass p false=1 := by
  have b := p.norm
  change (∑x : Bool×Bool,p.p x)=1 at b
  simp [labelMass,classMass,label,ordinary,X,Fintype.sum_prod_type,Fintype.sum_bool] at b ⊢
  linarith
theorem basic_hit (c : Bool) (z : Z) (x y : X) :
    hit (basic c z) (x,y)=(if ordinary x=c ∧ label y=z then 1 else 0) := by
  obtain ⟨a,b⟩ := x;obtain ⟨u,v⟩ := y;cases a <;> cases b <;> cases u <;> cases v <;> cases c <;> cases z with
  | none => decide
  | some z => cases z <;> decide
theorem basic_score (p : Law X) (c : Bool) (z : Z) :
    score p (basic c z)=classMass p c*labelMass p z := by
  unfold score classMass labelMass;rw [Fintype.sum_prod_type,sum_mul]
  apply sum_congr rfl;intro x _;rw [mul_sum];apply sum_congr rfl;intro y _
  rw [basic_hit];by_cases a : ordinary x=c <;> by_cases b : label y=z <;> simp [a,b]
theorem known_success (p : Law X) : ∃d : Policy,(2:ℝ)/9≤score p d := by
  obtain ⟨m,ab,norm⟩ := local_all p
  let s := classMass p true
  have pos (c) : 0≤classMass p c := sum_nonneg (fun x _ => by split <;> first | exact p.nn _ | exact le_rfl)
  have ss : s≤1 := by dsimp [s];linarith [pos false]
  by_cases high : 1/2≤s
  · refine ⟨basic true none,?_⟩;rw [basic_score,m];change (2:ℝ)/9≤s*s;nlinarith [sq_nonneg (s-1/2)]
  by_cases mid : 1/3≤s
  · refine ⟨basic false none,?_⟩;rw [basic_score,m];change (2:ℝ)/9≤classMass p false*s
    have ns : classMass p false=1-s := by dsimp [s];linarith
    rw [ns];nlinarith [mul_nonneg (sub_nonneg.mpr mid) (show 0≤2/3-s by linarith)]
  · have size : 2/3≤classMass p false := by dsimp [s] at mid;linarith
    have choice : ∃z : Z,1/3≤labelMass p z := by
      by_cases good : 1/3≤labelMass p (some true)
      · exact ⟨_,good⟩
      · exact ⟨some false,by linarith⟩
    obtain ⟨z,h⟩ := choice
    refine ⟨basic false z,?_⟩;rw [basic_score]
    nlinarith [mul_nonneg (sub_nonneg.mpr size) (sub_nonneg.mpr h)]
noncomputable def uniform : Law X := ⟨fun _ => 1/4,fun _ => by norm_num,by norm_num [X,Fintype.sum_prod_type,Fintype.sum_bool]⟩
noncomputable def exceptional : Law X :=
  ⟨fun x => if ordinary x then 0 else 1/2,fun x => by split <;> norm_num,
    by norm_num [X,ordinary,Fintype.sum_prod_type,Fintype.sum_bool]⟩
noncomputable def boundary : Law X :=
  ⟨fun x => (oneWeight x:ℝ)/6,fun x => by positivity,
   by norm_num [X,oneWeight,ordinary,Fintype.sum_prod_type,Fintype.sum_bool]⟩
theorem score_uniform (d : Policy) : score uniform d=all d/16 := by
  unfold score all count uniform;push_cast;rw [sum_div];apply sum_congr rfl;intro w _;ring
theorem score_exceptional (d : Policy) : score exceptional d=off d/4 := by
  unfold score off count exceptional;push_cast;rw [sum_div];apply sum_congr rfl;intro w _
  cases a : ordinary w.1 <;> cases b : ordinary w.2 <;> simp [a,b] <;> ring
theorem score_boundary (d : Policy) : score boundary d=crossing d/36 := by
  unfold score crossing count boundary;push_cast;rw [sum_div];apply sum_congr rfl;intro w _;ring
theorem compound (w : Policy→ℝ) (nn : ∀d,0≤w d) (norm : ∑d,w d=1) :
    (∑d,w d*score exceptional d)≤1/5 ∨ (∑d,w d*score uniform d)≤1/5 := by
  have point (d : Policy) : score exceptional d+4*score uniform d≤1 := by
    rw [score_uniform,score_exceptional];have h : (off d:ℝ)+(all d:ℝ)≤4 := by exact_mod_cast (finite_audit.1 d).1
    linarith
  have g := sum_le_sum (s:=univ) (fun d _ => mul_le_mul_of_nonneg_left (point d) (nn d))
  simp only [mul_add,mul_one,sum_add_distrib,norm] at g
  have eq (d) : w d*(4*score uniform d)=4*(w d*score uniform d) := by ring
  simp_rw [eq,←mul_sum] at g
  by_contra! h;linarith
theorem known_tight (d : Policy) : score boundary d≤2/9 := by
  rw [score_boundary];have h : (crossing d:ℝ)≤8 := by exact_mod_cast (finite_audit.1 d).2
  linarith
#print axioms normal
#print axioms finite_audit
#print axioms known_success
#print axioms compound
#print axioms known_tight
end QueryDiscount.Compound
