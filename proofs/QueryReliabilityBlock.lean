import QueryReliabilityProject
namespace QueryDiscount.Cert
open Finset Filter
open scoped BigOperators Topology
variable {X Q Z : Type} [Fintype X] [Nonempty X] [Fintype Q] [Fintype Z] [Nonempty Z]
theorem repeat_bound (M : Model X Q Z) (b : ℕ) {k : ℕ} (kp : 0<k) :
    (C M 1 b)^k≤C M k (k*(b+1)-1) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases empty : k=0
    · simp [empty]
    · have h := cross M k 1 (k*(b+1)-1) b
      have pos : 0<k*(b+1) := Nat.mul_pos (Nat.pos_of_ne_zero empty) (by omega)
      have eq : k*(b+1)-1+b+1=(k+1)*(b+1)-1 := by rw [Nat.succ_mul];omega
      rw [pow_succ,←eq]
      exact (mul_le_mul_of_nonneg_right (ih (Nat.pos_of_ne_zero empty)) (bounds M b _).1).trans h

theorem block_slack (t : ℝ) (tp : 0≤t) (r : ℕ) (rp : 0<r) :
    ∀ᶠ n : ℕ in atTop,0<n/r ∧ ⌊t*n⌋₊≤(n/r)*(⌊t*r⌋₊+1)-1 := by
  let b := ⌊t*r⌋₊
  let g : ℝ := b+1-t*r
  have gp : 0<g := by dsimp [g,b];linarith [Nat.lt_floor_add_one (t*r)]
  obtain ⟨K,hK⟩ := exists_nat_gt (t*r/g+1)
  filter_upwards [eventually_ge_atTop (K*r)] with n hn
  have big : K≤n/r := (Nat.le_div_iff_mul_le rp).mpr hn
  have Kr : (K:ℝ)≤((n/r:ℕ):ℝ) := by
    change (K:ℝ)≤((n/r:ℕ):ℝ);exact_mod_cast big
  have tr : 0≤t*r := mul_nonneg tp (Nat.cast_nonneg r)
  have kp : 0<n/r := by
    have kpos : 0<K := by exact_mod_cast (show (0:ℝ)<K by linarith [div_nonneg tr gp.le])
    exact kpos.trans_le big
  refine ⟨kp,?_⟩
  have lo : t*r<((n/r:ℕ):ℝ)*g := (div_lt_iff₀ gp).mp (by linarith)
  have mod := Nat.mod_lt n rp
  have os : n<((n/r)+1)*r := by
    have dd := Nat.div_add_mod n r
    rw [Nat.succ_mul];rw [Nat.mul_comm] at dd;omega
  have fact : t*n≤t*(((n/r:ℕ):ℝ)+1)*r := by
    have le : (n:ℝ)≤(((n/r:ℕ):ℝ)+1)*r := by exact_mod_cast os.le
    nlinarith [mul_le_mul_of_nonneg_left le tp]
  have lt : ⌊t*n⌋₊<(n/r)*(b+1) := by
    rw [Nat.floor_lt (by positivity)];push_cast;dsimp [g] at lo;nlinarith
  change ⌊t*n⌋₊≤(n/r)*(b+1)-1
  omega

theorem block_lower (M : Model X Q Z) {t : ℝ} (tp : 0≤t) (r : ℕ) (rp : 0<r)
    {d : ℝ} (dp : 0<d) (small : d<Ew M t r) :
    ∃m : ℝ,0<m ∧ ∀ᶠ n : ℕ in atTop,m*d^(n/r)≤Ew M t n := by
  classical
  let b := ⌊t*r⌋₊
  let e := Ew M t r
  let δ := 1-d/e
  have ep : 0<e := dp.trans small
  have dpos : 0<δ := by dsimp [δ];rw [sub_pos,div_lt_one ep];exact small
  have ds : δ<1 := by dsimp [δ];linarith [div_pos dp ep]
  obtain ⟨p,pp,pn,lb⟩ := smooth_hard (copies M (Fin r)) b dpos ds
  let N := reweight (copies M (Fin r)) p (fun x => (pp x).le)
  have eq : (1-δ)*err (copies M (Fin r)) b=d := by change (1-δ)*e=d;dsimp [δ];field_simp;ring
  rw [eq] at lb
  let m := univ.inf' (univ_nonempty : (univ : Finset (Fin r→X)).Nonempty) p
  have fl (x) : m≤p x := inf'_le _ (mem_univ x)
  obtain ⟨x,_,h⟩ := exists_mem_eq_inf' (univ_nonempty : (univ : Finset (Fin r→X)).Nonempty) p
  have mp : 0<m := by change 0<univ.inf' _ p;rw [h];exact pp x
  refine ⟨m,mp,?_⟩
  filter_upwards [block_slack t tp r rp] with n hn
  let k := n/r
  have power := pow_le_pow_left₀ dp.le lb k
  have cap := repeat_bound N b hn.1
  have pr := padded M (Nat.div_mul_le_self n r) (Classical.choice ‹Nonempty X›) p pp pn mp.le fl hn.2
  exact (mul_le_mul_of_nonneg_left (power.trans cap) mp.le).trans pr
#print axioms block_lower
end QueryDiscount.Cert
