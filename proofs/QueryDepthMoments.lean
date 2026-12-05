import QueryRiskMoment
namespace QueryDiscount.DepthMoments
open Finset
open scoped BigOperators
variable {X Q Z S : Type}

structure Table (X Q Z S : Type) where
  wt : X→ℕ
  test : Q→X→Bool
  target : X→Z
  cell : S→Finset X
  child : S→Q→Bool→S
  m : S→ℕ
  lo : S→ℕ
  hi : S→ℕ
  partition : ∀s q y,cell (child s q y)=(cell s).filter (fun x => test q x=y)
  leaf : ∀s z,(∀x∈cell s,target x=z) → m s=0 ∧ lo s=0 ∧ hi s=0
  mean : ∀s q,m s≤(∑x∈cell s,wt x)+m (child s q true)+m (child s q false)
  square : ∀s q,m s=(∑x∈cell s,wt x)+m (child s q true)+m (child s q false) →
    let a:=child s q true
    let b:=child s q false
    lo s ≤ (∑x∈cell s,wt x)+2*(m a+m b)+lo a+lo b ∧
    (∑x∈cell s,wt x)+2*(m a+m b)+hi a+hi b ≤ hi s

def cost (D : Table X Q Z S) (s : S) (T : Tree Q Z) := ∑x∈D.cell s,D.wt x*T.depth D.test x
def sqcost (D : Table X Q Z S) (s : S) (T : Tree Q Z) := ∑x∈D.cell s,D.wt x*(T.depth D.test x)^2

theorem physical (D : Table X Q Z S) (T : Tree Q Z) (s : S) (ex : ∀x∈D.cell s,T.output D.test x=D.target x) :
    D.m s≤cost D s T ∧ (cost D s T=D.m s → D.lo s ≤ sqcost D s T ∧ sqcost D s T≤D.hi s) := by
  induction T generalizing s with
  | leaf z =>
    obtain ⟨hm,hl,hh⟩ := D.leaf s z (fun x hx => (ex x hx).symm)
    simp [hm,hl,hh,cost,sqcost,Tree.depth]
  | ask q Y N iy ino =>
    have inside (y : Bool) (x : X) (hx : x∈D.cell (D.child s q y)) :
        x∈D.cell s ∧ D.test q x=y := mem_filter.mp (D.partition s q y ▸ hx)
    have yes := iy (D.child s q true) (fun x hx => by obtain ⟨u,v⟩ := inside _ _ hx;simpa [Tree.output,v] using ex x u)
    have no := ino (D.child s q false) (fun x hx => by obtain ⟨u,v⟩ := inside _ _ hx;simpa [Tree.output,v] using ex x u)
    let w := ∑x∈D.cell s,D.wt x
    have cs : cost D s (.ask q Y N)=w+cost D (D.child s q true) Y+cost D (D.child s q false) N := by
      simp only [cost,w,D.partition,sum_filter,←sum_add_distrib]
      apply sum_congr rfl;intro x _
      cases h : D.test q x <;> simp [Tree.depth,h] <;> ring
    have ss : sqcost D s (.ask q Y N)=w+2*(cost D (D.child s q true) Y+cost D (D.child s q false) N)+
        sqcost D (D.child s q true) Y+sqcost D (D.child s q false) N := by
      simp only [sqcost,cost,w,D.partition,sum_filter,Nat.mul_add,mul_sum,←sum_add_distrib]
      apply sum_congr rfl;intro x _
      cases h : D.test q x <;> simp [Tree.depth,h] <;> ring
    rw [cs,ss]
    have low : D.m s≤w+D.m (D.child s q true)+D.m (D.child s q false) := D.mean s q
    refine ⟨by omega,fun eq => ?_⟩
    have y : cost D (D.child s q true) Y=D.m (D.child s q true) := by omega
    have n : cost D (D.child s q false) N=D.m (D.child s q false) := by omega
    have reg : D.m s=w+D.m (D.child s q true)+D.m (D.child s q false) := by omega
    obtain ⟨a,b⟩ := D.square s q reg
    change D.lo s≤w+_+_+_ at a
    change w+_+_+_≤D.hi s at b
    obtain ⟨yl,yh⟩ := yes.2 y
    obtain ⟨nl,nh⟩ := no.2 n
    omega
#print axioms physical
end QueryDiscount.DepthMoments
