import QueryRationalLog
namespace QueryDiscount.PairCertificate
open RationalLog
abbrev Cell := ℕ × ℕ
abbrev Box := Cell × Cell
def canon (a b : Cell) : Box := if 3*a.1+a.2 ≤ 3*b.1+b.2 then (a,b) else (b,a)
def mass (S : Box) : ℕ := 6919*S.1.1*S.2.1+1381*(S.1.1*S.2.2+S.1.2*S.2.1)+319*S.1.2*S.2.2
def settled (U : Cell) := U.2==0 || U.1+U.2≤1
def kinds (S : Box) := [(false,false),(false,true),(true,false),(true,true)].filter fun (r,b) =>
  let c := if r then S.2 else S.1
  (!r || S.1!=S.2) && !settled c && (if b then c.2>0 else c.1>0)
def branch (S : Box) (r b y : Bool) : Box :=
  let u := if r then S.2 else S.1
  let v := if r then S.1 else S.2
  let w := if y then (if b then (0,1) else (1,0))
    else if b then (u.1,u.2-1) else (u.1-1,u.2)
  canon v w

structure Edge where
  row : Bool
  kind : Bool
  tilt : ℕ
  yes : ℕ
  no : ℕ
  plus : ℕ
  minus : ℕ
deriving Inhabited
structure Node where
  box : Box
  work : ℕ
  ent : ℕ
  edges : List Edge
deriving Inhabited

def edgeOK (logs : Array Claim) (nodes : Array Node) (i : ℕ) (e : Edge) : Bool :=
  let n := nodes[i]!
  let l := nodes[e.yes]!
  let r := nodes[e.no]!
  let a := mass n.box
  let b := mass l.box
  let c := mass r.box
  let p := logs[e.plus]!
  let m := logs[e.minus]!
  decide (e.yes < i ∧ e.no < i ∧ e.plus < logs.size ∧ e.minus < logs.size ∧
    0<e.tilt ∧ e.tilt < ticks ∧ 0<b ∧ 0<c ∧ b+c=a ∧
    l.box=branch n.box e.row e.kind true ∧ r.box=branch n.box e.row e.kind false ∧
    p.num*ticks*b=p.den*e.tilt*a ∧ m.num*ticks*c=m.den*(ticks-e.tilt)*a ∧
    n.work*ticks≤ticks*ticks+e.tilt*l.work+(ticks-e.tilt)*r.work ∧
    (e.tilt:ℤ)*(p.tick+l.ent)+((ticks-e.tilt:ℕ):ℤ)*(m.tick+r.ent)≤(ticks*n.ent:ℕ))
def nodeOK (logs : Array Claim) (nodes : Array Node) (i : ℕ) : Bool :=
  let n := nodes[i]!
  decide (n.edges.map (fun e => (e.row,e.kind))=kinds n.box ∧
          (n.edges=[] → n.work=0 ∧ n.ent=0)) &&
    n.edges.all (edgeOK logs nodes i)

def cnt (s : Fin 16) : Cell :=
  ((s.val.testBit 0).toNat+(s.val.testBit 1).toNat,
   (s.val.testBit 2).toNat+(s.val.testBit 3).toNat)

def rawbox (l r : Fin 16) := canon (cnt l) (cnt r)
def single (q : Fin 4) : Fin 16 := ⟨2^q.val,by fin_cases q <;> decide⟩
def without (l : Fin 16) (q : Fin 4) : Fin 16 := ⟨l.val-(single q).val,by omega⟩

/- Every informative raw test on either row is represented by a listed
canonical action with the actual yes and no cells. Rows may be exchanged. -/
set_option maxRecDepth 32000 in
set_option maxHeartbeats 0 in
theorem physical_kinds : ∀u v : Fin 16,∀q : Fin 4,
    u.val.testBit q.val=true → settled (cnt u)=false →
    ∃r : Bool,(r,decide (2≤q.val))∈kinds (rawbox u v) ∧
      branch (rawbox u v) r (decide (2≤q.val)) true=rawbox (single q) v ∧
      branch (rawbox u v) r (decide (2≤q.val)) false=rawbox (without u q) v := by decide

end QueryDiscount.PairCertificate
