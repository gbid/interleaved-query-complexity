import QueryExponentBounds
namespace QueryDiscount.Majority
open Finset
open scoped BigOperators
abbrev Q := Fin 3
abbrev X := Q→Bool
abbrev State := Q→Option Bool
def answer (x : X) := (x 0 && x 1) || (x 0 && x 2) || (x 1 && x 2)
def good (p : State) (x : X) := ∀q,p q=none ∨ p q=some (x q)
instance (p x) : Decidable (good p x) := inferInstanceAs (Decidable (∀q : Q,_ ∨ _))
def rank (p : State) := if ∃x y,good p x ∧ good p y ∧ answer x≠answer y then
    (univ.filter (fun q => p q=none)).card else 0
def advance (p : State) (q : Q) (b : Bool) := Function.update p q (some b)
set_option maxHeartbeats 1500000 in
theorem move : ∀p q, ∃b,rank p≤rank (advance p q b)+1 ∧
    ∀ x,good (advance p q b) x→good p x ∧ x q=b := by decide
theorem at_leaf : ∀p b,∃x,good p x ∧ (answer x≠b ∨ rank p=0) := by decide
def test (i : Q) (x : X) := x i
def tests {n} (q : Fin n×Q) (x : Fin n→X) := x q.1 q.2
theorem adversary {n} (T : Tree (Fin n×Q) (Fin n→Bool)) (p : Fin n→State) :
    ∃x,(∀i,good (p i) (x i)) ∧ ((T.output tests x)≠(fun i => answer (x i)) ∨
      ∑i,rank (p i)≤T.depth tests x) := by
  classical
  induction T generalizing p with
  | leaf z =>
    choose f ok using fun i => at_leaf (p i) (z i)
    refine ⟨f,fun i => (ok i).1,?_⟩
    by_cases h : z=fun i => answer (f i)
    · right;change ∑i,rank (p i)≤0
      have t i : rank (p i)=0 := (ok i).2.resolve_left (by simpa using (congrFun h i).symm)
      simp [t]
    · exact Or.inl h
  | ask q a b ia ib =>
    obtain ⟨r,bound,consistent⟩ := move (p q.1) q.2
    let s := Function.update p q.1 (advance (p q.1) q.2 r)
    have lift (x : Fin n→X) (ok : ∀i,good (s i) (x i)) :
        (∀i,good (p i) (x i)) ∧ tests q x=r := by
      have loc := consistent (x q.1) (by simpa [s] using ok q.1)
      refine ⟨?_,loc.2⟩;intro i;by_cases eq : i=q.1
      · subst i;exact loc.1
      · simpa [s,eq] using ok i
    have rb : ∑i,rank (p i)≤(∑i,rank (s i))+1 := by
      have same : ∑ i∈univ.erase q.1,rank (s i)=∑ i∈univ.erase q.1,rank (p i) := by
        apply sum_congr rfl;intro i hi;simp [s,(mem_erase.mp hi).1]
      rw [←sum_erase_add _ _ (mem_univ q.1),←sum_erase_add _ (fun i => rank (s i)) (mem_univ q.1),same]
      simp only [s,Function.update_self];omega
    cases r with
    | false =>
      obtain ⟨x,ok,con⟩ := ib s
      obtain ⟨goodx,e⟩ := lift x ok
      refine ⟨x,goodx,?_⟩;simp only [Tree.output,Tree.depth,e,Bool.false_eq_true,ite_false]
      exact con.imp_right fun h => by omega
    | true =>
      obtain ⟨x,ok,con⟩ := ia s
      obtain ⟨goodx,e⟩ := lift x ok
      refine ⟨x,goodx,?_⟩;simp only [Tree.output,Tree.depth,e,ite_true]
      exact con.imp_right fun h => by omega
def triple (a b c : Q) : Tree Q Bool :=
  .ask a (.ask b (.leaf true) (.ask c (.leaf true) (.leaf false)))
    (.ask b (.ask c (.leaf true) (.leaf false)) (.leaf false))
def order (i : Q) := triple i (i+1) (i+2)
theorem order_ok : ∀i x,(order i).output test x=answer x := by decide
theorem total_depth : ∀x,(∑i,(order i).depth test x)≤8 := by decide
theorem every_prior (v : X→ℝ) (pos : ∀x,0≤v x) (norm : ∑x,v x=1) :
    ∃ T : Tree Q Bool,(∀x,T.output test x=answer x) ∧ (∑x,v x*T.depth test x)≤8/3 := by
  let c (i : Q) := ∑ x,v x*(order i).depth test x
  have bound : ∑i,c i≤8 := calc
    _ = ∑x,v x*∑i,((order i).depth test x:ℝ) := by unfold c;rw [sum_comm];simp [mul_sum]
    _ ≤ ∑x,v x*8 := sum_le_sum (fun x _ => mul_le_mul_of_nonneg_left (by exact_mod_cast total_depth x) (pos x))
    _ = _ := by rw [←sum_mul,norm,one_mul]
  have h : ∃i,c i≤8/3 := by
    by_contra! no
    have d := sum_lt_sum_of_nonempty (s:=univ) (by exact univ_nonempty) (fun i _ => no i)
    simp [Q] at d;linarith
  obtain ⟨i,hi⟩ := h;exact ⟨order i,order_ok i,hi⟩
#print axioms every_prior
noncomputable def model : Model X Q Bool := ⟨fun _ => 1/8,fun _ => by norm_num,test,fun x b => decide (b=answer x)⟩

theorem lower (n : ℕ) (np : 0<n) : (1/8:ℝ)^n≤1-bestSuccess model (11/4) n := by
  classical
  have up : bestSuccess model (11/4) n≤1-(1/8:ℝ)^n := by
    apply csSup_le (achieved_nonempty model false (by norm_num) n)
    rintro u ⟨T,bd,rfl⟩
    obtain ⟨x,_,e⟩ := adversary T (fun _ => fun _ => none)
    have hr : rank (fun _ => none)=3 := by decide
    have no : T.output tests x≠fun i => answer (x i) := e.resolve_right (by
      simp only [hr,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul];intro low
      have b := bd x;change (T.depth tests x:ℝ)≤11/4*n at b
      have v : (n:ℝ)*3≤T.depth tests x := by exact_mod_cast low
      have := Nat.cast_pos (α:=ℝ).mpr np;linarith)
    let N := copies model (Fin n)
    have miss : accepted N T x=0 := by
      have inv : ¬∀i,T.output tests x i=answer (x i) := fun h => no (funext h)
      have bad : N.valid x (T.output N.test x)=false := by
        obtain ⟨i,hi⟩ := not_forall.mp inv
        simp [N,copies,model,test];exact ⟨i,hi⟩
      simp [accepted,bad]
    have m (z : Fin n→X) : N.mass z=(1/8:ℝ)^n := by simp [N,copies,model]
    have dom (z : Fin n→X) : accepted N T z≤N.mass z := by unfold accepted;split;exact le_rfl;exact N.nonneg _
    have d := sum_le_sum (s:=univ.erase x) (fun z _ => dom z)
    have norm : ∑z,N.mass z=1 := by simp [m,X,Q]
    rw [←sum_erase_add _ _ (mem_univ x),m] at norm
    change ∑z∈blocks (univ:Finset X) n,accepted N T z≤_
    simp only [blocks,Fintype.piFinset_univ]
    rw [←sum_erase_add _ _ (mem_univ x),miss];linarith
  linarith
#print axioms lower
end QueryDiscount.Majority
