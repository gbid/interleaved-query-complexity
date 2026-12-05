import QueryPathVariance

namespace QueryDiscount.VarianceClock
open Finset
open scoped BigOperators

/-- Only mean-optimal informative queries are included. Each action has its
conditional branch probability and its one-step work variance. -/
inductive Game where
  | leaf
  | node (n : ℕ) (p g : Fin (n+1)→ℝ) (child : Fin (n+1)→Bool→Game)

def avg (p a b : ℝ) := p*a+(1-p)*b

def lower : Game → ℝ
  | .leaf => 0
  | .node _ p g c => univ.inf' univ_nonempty (fun j => g j+avg (p j) (lower (c j true)) (lower (c j false)))

def upper : Game → ℝ
  | .leaf => 0
  | .node _ p g c => univ.sup' univ_nonempty (fun j => g j+avg (p j) (upper (c j true)) (upper (c j false)))

def regular : Game → Prop
  | .leaf => True
  | .node _ p g c => (∀j,0≤p j ∧ p j≤1 ∧ 0≤g j) ∧ ∀j y,regular (c j y)

def checked (a b : ℝ) : Game → Prop
  | .leaf => True
  | G@(.node _ _ _ c) => upper G/b≤lower G/a ∧ ∀j y,checked a b (c j y)

/-- Every branch has a separate time allocation. The physical algorithm can
store the resulting label with its row's local history. -/
def fits (a b : ℝ) : Game → ℝ → Prop
  | .leaf,r => r=0
  | .node _ p g c,r => ∀j,∃s t, fits a b (c j true) s ∧ fits a b (c j false) t ∧
      g j/b≤r-avg (p j) s t ∧ r-avg (p j) s t≤g j/a

private theorem monoAvg {p v w V W : ℝ} (p0 : 0≤p) (p1 : p≤1) (l : v≤V) (r : w≤W) :
    avg p v w≤avg p V W := add_le_add (mul_le_mul_of_nonneg_left l p0)
      (mul_le_mul_of_nonneg_left r (by linarith))

private theorem avgRange {p : ℝ} (p0 : 0≤p) (p1 : p≤1) {s S t T r : ℝ} (ss : s≤S) (tt : t≤T)
    (lo : avg p s t≤r) (hi : r≤avg p S T) :
    ∃v w,s≤v ∧ v≤S ∧ t≤w ∧ w≤T ∧ avg p v w=r := by
  let d := avg p S T-avg p s t
  by_cases z : d=0
  · exact ⟨s,t,le_rfl,ss,le_rfl,tt,by dsimp [d] at z;linarith⟩
  have dp : 0<d := lt_of_le_of_ne (sub_nonneg.mpr (monoAvg p0 p1 ss tt)) (Ne.symm z)
  let k := (r-avg p s t)/d
  have k0 : 0≤k := div_nonneg (by linarith) dp.le
  have k1 : k≤1 := (div_le_one dp).mpr (by dsimp [d];linarith)
  have both (u U : ℝ) (uU : u≤U) : u≤u+k*(U-u) ∧ u+k*(U-u)≤U := by
    constructor <;> nlinarith [mul_nonneg k0 (sub_nonneg.mpr uU),mul_nonneg (sub_nonneg.mpr k1) (sub_nonneg.mpr uU)]
  refine ⟨_,_,(both s S ss).1,(both s S ss).2,(both t T tt).1,(both t T tt).2,?_⟩
  have eq : k*d=r-avg p s t := div_mul_cancel₀ _ dp.ne'
  dsimp [d,avg] at eq ⊢
  linarith only [eq]

private theorem range (G : Game) {a b : ℝ} (a0 : 0<a) (ab : a≤b) (ok : regular G) {r : ℝ} :
    fits a b G r ↔ checked a b G ∧ upper G/b≤r ∧ r≤lower G/a := by
  have b0 := a0.trans_le ab
  induction G generalizing r with
  | leaf => simp [fits,checked,lower,upper];constructor <;> intro h <;> grind
  | node n p g c ih =>
    let G := Game.node n p g c
    let L j := avg (p j) (upper (c j true)/b) (upper (c j false)/b)
    let H j := avg (p j) (lower (c j true)/a) (lower (c j false)/a)
    have low (j) : g j/b+L j=(g j+avg (p j) (upper (c j true)) (upper (c j false)))/b := by dsimp [L,avg];ring
    have high (j) : g j/a+H j=(g j+avg (p j) (lower (c j true)) (lower (c j false)))/a := by dsimp [H,avg];ring
    constructor
    · intro fit
      have action j : g j/b+L j≤r ∧ r≤g j/a+H j ∧ ∀y,checked a b (c j y) := by
        obtain ⟨s,t,fs,ft,dlo,dhi⟩ := fit j
        obtain ⟨hs,ls,us⟩ := (ih j true (ok.2 j true)).mp fs
        obtain ⟨ht,lt,ut⟩ := (ih j false (ok.2 j false)).mp ft
        have lo : L j≤avg (p j) s t := monoAvg (ok.1 j).1 (ok.1 j).2.1 ls lt
        have hi : avg (p j) s t≤H j := monoAvg (ok.1 j).1 (ok.1 j).2.1 us ut
        exact ⟨by linarith,by linarith,fun y => by cases y <;> assumption⟩
      have lo : upper G/b≤r := by
        apply (div_le_iff₀ b0).mpr
        apply sup'_le;intro j _
        apply (div_le_iff₀ b0).mp
        rw [←low];exact (action j).1
      have hi : r≤lower G/a := by
        apply (le_div_iff₀ a0).mpr
        apply le_inf';intro j _
        apply (le_div_iff₀ a0).mp
        rw [←high];exact (action j).2.1
      exact ⟨⟨lo.trans hi,fun j => (action j).2.2⟩,lo,hi⟩
    · rintro ⟨checkedG,lo,hi⟩ j
      have edges (y) : upper (c j y)/b≤lower (c j y)/a := by
        have hh := checkedG.2 j y
        cases e : c j y with
        | leaf => simp [upper,lower]
        | node => rw [e] at hh;exact hh.1
      have vlow : g j/b+L j≤r := by
        rw [low]
        exact (div_le_div_of_nonneg_right (le_sup' (s:=univ) _ (mem_univ j)) b0.le).trans lo
      have vhigh : r≤g j/a+H j := by
        rw [high]
        exact hi.trans (div_le_div_of_nonneg_right (inf'_le (s:=univ) _ (mem_univ j)) a0.le)
      have gg : g j/b≤g j/a := div_le_div_of_nonneg_left (ok.1 j).2.2 a0 ab
      let v := max (L j) (r-g j/a)
      have vmin : L j≤v := le_max_left .. 
      have vmax : v≤H j := max_le (monoAvg (ok.1 j).1 (ok.1 j).2.1 (edges true) (edges false)) (by linarith)
      have dl : v≤r-g j/b := max_le (by linarith) (by linarith)
      have dh : r-g j/a≤v := le_max_right ..
      obtain ⟨s,t,ls,us,lt,ut,e⟩ := avgRange (ok.1 j).1 (ok.1 j).2.1 (edges true) (edges false) vmin vmax
      exact ⟨s,t,(ih j true (ok.2 j true)).mpr ⟨checkedG.2 j true,ls,us⟩,
        (ih j false (ok.2 j false)).mpr ⟨checkedG.2 j false,lt,ut⟩,by linarith,by linarith⟩

theorem certificate (G : Game) (ok : regular G) (pos : 0<lower G) (order : lower G≤upper G) :
    fits (lower G) (upper G) G 1 ↔ checked (lower G) (upper G) G := by
  rw [range G pos order ok]
  simp [div_self pos.ne',div_self (pos.trans_le order).ne']

#print axioms certificate
end QueryDiscount.VarianceClock
