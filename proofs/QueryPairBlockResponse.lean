import QueryPairResponse
namespace QueryDiscount.PairCertificate
open Finset RationalLog
open scoped BigOperators
noncomputable section

structure Record where
  ix : index
  masks : Masks
  matchState : 0<weight masks → fits ix masks

def source (g : Record) (j : Ask) (y : Bool) : ℝ := weight (split g.masks j y)/(weight g.masks:ℝ)
theorem source_norm (g : Record) (j : Ask) (hp : 0<weight g.masks) : (∑y,source g j y)=1 := by
  simp only [Fintype.sum_bool,source,←add_div,←Nat.cast_add]
  rw [finite_cells.2.2.2.1,div_self (by exact_mod_cast hp.ne')]

theorem children (i : index) (e : Edge) (he : e∈nodes[i.val]!.edges) : e.yes<53 ∧ e.no<53 := by
  have hi : i.val<nodes.size := by rw [root_ok.1];exact i.isLt
  have hn := List.all_eq_true.mp edges_ok _ (List.mem_range.mpr hi)
  simp only [nodeOK,Bool.and_eq_true,decide_eq_true_eq] at hn
  have h := List.all_eq_true.mp hn.2 _ he
  simp only [edgeOK,decide_eq_true_eq] at h
  exact ⟨h.1.trans i.isLt,h.2.1.trans i.isLt⟩

abbrev priced (a l δ : ℝ) := ∀i,∀hi:i<nodes.size,∀e∈nodes[i]!.edges,
  (∑y,tilt e y*Real.exp (-a*(W (arrive e y)-W i+1+δ)))≤1 ∧
  (∑y,tilt e y*Real.exp (l*(like i e y+K (arrive e y)-K i-δ)))≤1

theorem block_move (a l δ : ℝ) (ap : 0≤a) (lp : 0≤l) (dp : 0≤δ)
    (prices : priced a l δ) (g : Record) (j : Ask) (hp : 0<weight g.masks) :
    ∃ (next : Bool→Record) (q inc : Bool→ℝ),
      (∀y,(next y).masks=split g.masks j y) ∧ (∑y,q y)=1 ∧
      (∀y,source g j y*Real.exp (inc y)=q y) ∧
      (∑y,q y*Real.exp (-a*(W (next y).ix-W g.ix+1+δ)))≤1 ∧
      (∑y,q y*Real.exp (l*(inc y+K (next y).ix-K g.ix-δ)))≤1 := by
  have hi : g.ix.val<nodes.size := root_ok.1.symm ▸ g.ix.isLt
  rcases response g.ix g.masks j hp (g.matchState hp) with pass|act
  · let child (y : Bool) : Record := ⟨g.ix,split g.masks j y,pass y⟩
    refine ⟨child,source g j,fun _ => 0,fun _ => rfl, source_norm g j hp,fun _ => by simp,?_,?_⟩
    · simp only [child,sub_self,zero_add,←sum_mul,source_norm g j hp,one_mul]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
    · simp only [child,zero_add,sub_self,zero_sub,←sum_mul,source_norm g j hp,one_mul]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos lp (by linarith))
  · obtain ⟨e,he,ly,ln,ey,en⟩ := act
    have ch := children g.ix e he
    let child : Bool→Record := fun y => if y then ⟨⟨e.yes,ch.1⟩,split g.masks j true,fun _ => ly⟩
      else ⟨⟨e.no,ch.2⟩,split g.masks j false,fun _ => ln⟩
    have p := mean_bounds g.ix hi e he
    have pos : 0<mass nodes[g.ix.val]!.box := by
      by_contra! h
      have z := Nat.eq_zero_of_le_zero h
      have t := (p.2.1 true).2
      simp [nominal,yesP,z] at t
    have nom (y : Bool) : source g j y=nominal g.ix e y := by
      cases y with
      | false =>
        apply (div_eq_div_iff (by exact_mod_cast hp.ne') (by exact_mod_cast pos.ne')).mpr
        exact_mod_cast en
      | true =>
        apply (div_eq_div_iff (by exact_mod_cast hp.ne') (by exact_mod_cast pos.ne')).mpr
        exact_mod_cast ey
    have arr (y : Bool) : (child y).ix.val=arrive e y := by cases y <;> rfl
    refine ⟨child,tilt e,like g.ix e,fun y => by cases y <;> rfl,p.1,?_,?_,?_⟩
    · intro y;rw [nom y,like,Real.exp_log (div_pos (p.2.1 y).1 (p.2.1 y).2)]
      field_simp [((p.2.1 y).2).ne']
    · simp_rw [arr];exact (prices g.ix hi e he).1
    · simp_rw [arr];exact (prices g.ix hi e he).2
#print axioms block_move
end
end QueryDiscount.PairCertificate
