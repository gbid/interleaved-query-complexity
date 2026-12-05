import QueryPairData
namespace QueryDiscount.PairCertificate
open RationalLog
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000
noncomputable section

def W (i : ℕ) : ℝ := nodes[i]!.work/ticks
def K (i : ℕ) : ℝ := nodes[i]!.ent/ticks
def prob (e : Edge) : ℝ := e.tilt/ticks
def yesP (i : ℕ) (e : Edge) : ℝ := mass (nodes[e.yes]!.box) / (mass (nodes[i]!.box):ℝ)
def noP (i : ℕ) (e : Edge) : ℝ := mass (nodes[e.no]!.box) / (mass (nodes[i]!.box):ℝ)

private theorem ratio (j q a b : ℕ) (hj : j<logs.size) (ap : 0<a) (bp : 0<b)
    (link : logs[j]!.num*ticks*b=logs[j]!.den*q*a) :
    Real.log (((q:ℝ)/ticks)/((b:ℝ)/a))≤(logs[j]!.tick:ℝ)/ticks := by
  have ok := List.all_eq_true.mp logs_ok _ (List.mem_range.mpr hj)
  simp only [valid,decide_eq_true_eq] at ok
  have dp : (0:ℝ)<logs[j]!.den := by exact_mod_cast ok.2.1
  have posA : (0:ℝ)<a := by exact_mod_cast ap
  have posB : (0:ℝ)<b := by exact_mod_cast bp
  have posT : (0:ℝ)<ticks := by norm_num [ticks]
  have H : (logs[j]!.num:ℝ)*ticks*b=logs[j]!.den*q*a := by exact_mod_cast link
  have eq : ((q:ℝ)/ticks)/((b:ℝ)/a)=(logs[j]!.num:ℝ)/logs[j]!.den := by
    field_simp [dp.ne',posA.ne',posB.ne',posT.ne'];linarith
  rw [eq];exact trueLog _ hj

theorem local_bounds (i : ℕ) (hi : i<nodes.size) (e : Edge) (he : e∈nodes[i]!.edges) :
    0<prob e ∧ prob e<1 ∧ 0<yesP i e ∧ 0<noP i e ∧ yesP i e+noP i e=1 ∧
    W i ≤ 1+prob e*W e.yes+(1-prob e)*W e.no ∧
    prob e*(Real.log (prob e/yesP i e)+K e.yes)+
      (1-prob e)*(Real.log ((1-prob e)/noP i e)+K e.no) ≤ K i := by
  have node := List.all_eq_true.mp edges_ok _ (List.mem_range.mpr hi)
  simp only [nodeOK,Bool.and_eq_true,decide_eq_true_eq] at node
  have edge := List.all_eq_true.mp node.2 _ he
  simp only [edgeOK,decide_eq_true_eq] at edge
  obtain ⟨hl,hr,kp,km,qp,qs,bp,cp,total,bl,br,ly,ln,w,k⟩ := edge
  let a := mass (nodes[i]!.box)
  let b := mass (nodes[e.yes]!.box)
  let c := mass (nodes[e.no]!.box)
  have ap : 0<a := by dsimp [a];omega
  have tpos : (0:ℝ)<ticks := by norm_num [ticks]
  have lpos : 0<prob e := div_pos (by exact_mod_cast qp) tpos
  have lsmall : prob e<1 := (div_lt_one tpos).mpr (by exact_mod_cast qs)
  have na : (0:ℝ)<a := by exact_mod_cast ap
  have nb : (0:ℝ)<b := by exact_mod_cast bp
  have nc : (0:ℝ)<c := by exact_mod_cast cp
  have sum : (b:ℝ)+c=a := by exact_mod_cast total
  have comp : ((ticks-e.tilt:ℕ):ℝ)/ticks=1-prob e := by
    rw [Nat.cast_sub qs.le,sub_div,div_self tpos.ne'];rfl
  have lh := ratio _ _ a b kp ap bp ly
  have rh := ratio _ _ a c km ap cp ln
  rw [comp] at rh
  refine ⟨lpos,lsmall,div_pos nb na,div_pos nc na,?_,?_,?_⟩
  · change (b:ℝ)/a+c/a=1
    rw [←add_div,sum,div_self na.ne']
  · have hh : (nodes[i]!.work:ℝ)*ticks ≤ (ticks:ℝ)*ticks+e.tilt*nodes[e.yes]!.work+
          ((ticks-e.tilt:ℕ):ℝ)*nodes[e.no]!.work := by exact_mod_cast w
    unfold W prob
    rw [Nat.cast_sub qs.le] at hh
    field_simp [tpos.ne'];nlinarith
  · have hh : (e.tilt:ℝ)*((logs[e.plus]!.tick:ℝ)+nodes[e.yes]!.ent)+
          ((ticks-e.tilt:ℕ):ℝ)*((logs[e.minus]!.tick:ℝ)+nodes[e.no]!.ent)≤
          (ticks:ℝ)*nodes[i]!.ent := by exact_mod_cast k
    have A : Real.log (prob e/yesP i e)≤(logs[e.plus]!.tick:ℝ)/ticks := lh
    have B : Real.log ((1-prob e)/noP i e)≤(logs[e.minus]!.tick:ℝ)/ticks := rh
    apply (add_le_add (mul_le_mul_of_nonneg_left (add_le_add A (le_refl _)) lpos.le)
      (mul_le_mul_of_nonneg_left (add_le_add B (le_refl _)) (by linarith : 0≤1-prob e))).trans
    unfold K prob
    rw [Nat.cast_sub qs.le] at hh
    field_simp [tpos.ne'];nlinarith

theorem margins : 2*(9931/5000:ℝ)<W 52 ∧ K 52<9761/100000 := by
  obtain ⟨_,_,w,k⟩ := root_ok
  have a : (397244000:ℝ)<nodes[52]!.work := by exact_mod_cast w
  have b : (nodes[52]!.ent:ℝ)<9761000 := by exact_mod_cast k
  unfold W K ticks
  constructor <;> linarith

private theorem lin_log (x y : ℝ) (xp : 0<x) (yp : 0<y) :
    Real.log x≤Real.log y+(x-y)/y := by
  have H := Real.log_le_sub_one_of_pos (div_pos xp yp)
  rw [Real.log_div xp.ne' yp.ne'] at H
  rw [sub_div,div_self yp.ne'];linarith

def z : ℝ := 150536/100000
def r : ℝ := 593348/100000
def wgt : ℝ := 386862/1000000
def ordinary (p : ℝ) := (1-p)*(z+z^2)/2+p*z^3
def exceptional (p : ℝ) := p*r/2+(1-p/2)*r^2
def p₀ : ℝ := 52690960214342838/305159324274109375

theorem known_price (p : ℝ) (hp : 0≤p) (sp : p≤1) :
    wgt*Real.log (ordinary p)+(1-wgt)*Real.log (exceptional p)-
      (9931/5000)*(wgt*Real.log z+(1-wgt)*Real.log r) ≤ -(489/10000 : ℝ) := by
  have A0 : 0<ordinary p₀ := by norm_num [ordinary,p₀,z]
  have B0 : 0<exceptional p₀ := by norm_num [exceptional,p₀,r]
  have A : 0<ordinary p := by unfold ordinary z;nlinarith
  have B : 0<exceptional p := by unfold exceptional r;nlinarith
  have al := lin_log _ _ A A0
  have bl := lin_log _ _ B B0
  have eq : wgt*((ordinary p-ordinary p₀)/ordinary p₀)+
      (1-wgt)*((exceptional p-exceptional p₀)/exceptional p₀)=0 := by
    unfold wgt ordinary exceptional z r p₀;norm_num;ring
  have wp : 0≤wgt := by norm_num [wgt]
  have ws : 0≤1-wgt := by norm_num [wgt]
  have agg := add_le_add (mul_le_mul_of_nonneg_left al wp) (mul_le_mul_of_nonneg_left bl ws)
  have Z:=trueLog 125 (by decide)
  have R:=trueLog 126 (by decide)
  have U:=trueLog 127 (by decide)
  have V:=trueLog 128 (by decide)
  have ans (i a b : ℕ) (c : ℤ)
      (cert : logs[i]!.num=a ∧ logs[i]!.den=b ∧ logs[i]!.tick=c)
      (hi : i<logs.size) : Real.log ((a:ℝ)/b)≤(c:ℝ)/100000000 := by
    have H := trueLog i hi
    rwa [cert.1,cert.2.1,cert.2.2] at H
  clear Z R U V
  have Z:=ans 125 12500 18817 (-40903205) (by decide) (by decide)
  have R:=ans 126 25000 148337 (-178061086) (by decide) (by decide)
  have U:=ans 127 1011161140410530776737 470493316650390625000 76507286 (by decide) (by decide)
  have V:=ans 128 1804777208233149462649 55227482910156250000 348673175 (by decide) (by decide)
  norm_num only [Int.cast_neg,Int.cast_ofNat,Nat.cast_ofNat] at Z R U V
  rw [show (12500/18817:ℝ)=z⁻¹ by norm_num [z],Real.log_inv] at Z
  rw [show (25000/148337:ℝ)=r⁻¹ by norm_num [r],Real.log_inv] at R
  rw [←show ordinary p₀=(1011161140410530776737/470493316650390625000:ℝ) by norm_num [ordinary,p₀,z]] at U
  rw [←show exceptional p₀=(1804777208233149462649/55227482910156250000:ℝ) by norm_num [exceptional,p₀,r]] at V
  unfold wgt at eq agg ⊢
  linarith
#print axioms local_bounds
#print axioms margins
#print axioms known_price
end
end QueryDiscount.PairCertificate
