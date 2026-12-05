import QueryPairConfiguration
namespace QueryDiscount.PairCertificate
open Finset
open scoped BigOperators
noncomputable section

def initial : Record := ⟨52,(15,15),fun _ => by unfold fits;decide⟩
theorem initial_law : cell initial.masks=univ ∧ (∑x,model.mass x)=1 ∧
    ∀x,(319/40000:ℝ)≤model.mass x := by
  have full : cell initial.masks=univ := by decide
  refine ⟨full,?_,?_⟩
  · have H := physical_mass initial.masks
    rw [full] at H
    change (∑x,model.mass x)=_ at H
    have e : weight initial.masks=40000 := raw_partitions.2.2.2
    simpa [e] using H
  · intro x
    apply div_le_div_of_nonneg_right _ (by norm_num)
    exact_mod_cast raw_partitions.2.2.1 x.1 x.2

theorem finite_gap : ∃a>0,∃l>0,∀m b : ℕ, (b:ℝ)≤(397241/100000)*m →
    ∀T : Tree (Fin m×Ask) (Fin m→Out),
      (∀x,T.depth (copies model (Fin m)).test x≤b) →
      (319/40000:ℝ)*Real.exp (-(9761/100000)*m)*
        (1-Real.exp (-a*(m/100000))-Real.exp (-l*(m/1000000))) ≤
        1-successMass (copies model (Fin m)) (blocks univ m) T := by
  classical
  let δ : ℝ := 1/10000000
  obtain ⟨a,ap,l,lp,H⟩ := finite_certificate δ (by norm_num [δ])
  refine ⟨a,ap,l,lp,?_⟩
  intro m b budget T cap
  let S : Cert.Box Atom (Fin m) := fun _ => univ
  let L : ℝ := 9761/100000*m
  let U := fun _ : Fin m => initial
  have boxU : box U=S := by funext i;exact initial_law.1
  have norm := initial_law.2.1
  have ms : Cert.mass model S=1 := by simp [S,Cert.mass,Cert.localMass,norm]
  have C := H m b U L
  rw [boxU,ms,one_mul] at C
  have wm : (397244/100000:ℝ)<W initial.ix := by
    have t : 397244000<nodes[52]!.work := root_ok.2.2.1
    have t' : (397244000:ℝ)<nodes[52]!.work := by exact_mod_cast t
    change _<(nodes[52]!.work:ℝ)/100000000;linarith
  have km : K initial.ix < (97604/1000000:ℝ) := by
    have t : nodes[52]!.ent<9760400 := by decide
    have t' : (nodes[52]!.ent:ℝ)<9760400 := by exact_mod_cast t
    change (nodes[52]!.ent:ℝ)/100000000 < _;linarith
  have workDelta : (m:ℝ)/100000 ≤ total W U-(1+δ)*b := by
    simp [total,U,δ]
    nlinarith [mul_le_mul_of_nonneg_left wm.le (Nat.cast_nonneg m)]
  have entDelta : (m:ℝ)/1000000≤L-total K U-δ*b := by
    simp [total,U,δ,L]
    nlinarith [mul_le_mul_of_nonneg_left km.le (Nat.cast_nonneg m)]
  have ew : badWork a δ (total W U) b ≤ Real.exp (-a*(m/100000)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left workDelta (neg_nonpos.mpr ap.le))
  have el : badLike l δ (total K U) L b ≤ Real.exp (-l*(m/1000000)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left entDelta (neg_nonpos.mpr lp.le))
  have lo : Real.exp (-L)*(1-Real.exp (-a*(m/100000))-Real.exp (-l*(m/1000000))) ≤
      Cert.value model b S :=
    (mul_le_mul_of_nonneg_left (by linarith : 1-Real.exp (-a*(m/100000))-Real.exp (-l*(m/1000000)) ≤
       1-badWork a δ (total W U) b-badLike l δ (total K U) L b) (Real.exp_nonneg _)).trans C
  have loss := Cert.physical_bound model (m:=319/40000) (by norm_num)
    initial_law.2.2 norm T b S (fun x _ => cap x)
  rw [Cert.root_loss model norm T] at loss
  calc
    _ = (319/40000)* (Real.exp (-L)*(1-Real.exp (-a*(m/100000))-Real.exp (-l*(m/1000000)))) := by
      dsimp [L];ring_nf
    _ ≤ _ := (mul_le_mul_of_nonneg_left lo (by norm_num)).trans loss

#print axioms finite_gap
end
end QueryDiscount.PairCertificate
