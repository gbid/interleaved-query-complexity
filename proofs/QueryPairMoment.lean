import QueryPairBellman
namespace QueryDiscount.PairCertificate
open Finset Filter
open scoped BigOperators Topology
noncomputable section

def tilt (e : Edge) (y : Bool) := if y then prob e else 1-prob e
def nominal (i : ℕ) (e : Edge) (y : Bool) := if y then yesP i e else noP i e
def arrive (e : Edge) (y : Bool) := if y then e.yes else e.no
def like (i : ℕ) (e : Edge) (y : Bool) := Real.log (tilt e y/nominal i e y)

theorem mean_bounds (i : ℕ) (hi : i<nodes.size) (e : Edge) (he : e∈nodes[i]!.edges) :
    (∑y,tilt e y)=1 ∧ (∀y,0<tilt e y ∧ 0<nominal i e y) ∧
    (∑y,tilt e y*(-(W (arrive e y)-W i+1)))≤0 ∧
    (∑y,tilt e y*(like i e y+K (arrive e y)-K i))≤0 := by
  obtain ⟨p,q,a,b,tot,w,k⟩ := local_bounds i hi e he
  refine ⟨by simp [Fintype.sum_bool,tilt],?_,?_,?_⟩
  · intro y;cases y <;> simp [tilt,nominal,p,a,b,sub_pos.mpr q]
  · simp [Fintype.sum_bool,tilt,arrive];nlinarith
  · simp [Fintype.sum_bool,tilt,nominal,arrive,like];nlinarith

theorem finite_prices (δ : ℝ) (dp : 0<δ) :
    ∃a>0,∃l>0,∀i,∀hi:i<nodes.size,∀e∈nodes[i]!.edges,
      (∑y,tilt e y*Real.exp (-a*(W (arrive e y)-W i+1+δ)))≤1 ∧
      (∑y,tilt e y*Real.exp (l*(like i e y+K (arrive e y)-K i-δ)))≤1 := by
  classical
  let f (i : ℕ) (e : Edge) (y : Bool) := -(W (arrive e y)-W i+1)
  let g (i : ℕ) (e : Edge) (y : Bool) := like i e y+K (arrive e y)-K i
  have pick (c : ℕ→Edge→Bool→ℝ)
      (h : ∀ i,∀hi:i<nodes.size,∀e∈nodes[i]!.edges,(∑y,tilt e y*c i e y)≤0) :
      ∃u>0,∀i,∀hi:i<nodes.size,∀e∈nodes[i]!.edges,
        (∑ y,tilt e y*Real.exp (u*(c i e y-δ)))<1 := by
    have H : ∀ᶠ u in 𝓝[>] (0:ℝ),∀i∈range nodes.size,∀e∈nodes[i]!.edges.toFinset,
        (∑y,tilt e y*Real.exp (u*(c i e y-δ)))<1 := by
      apply (eventually_all_finset _).mpr
      intro i hi
      apply (eventually_all_finset _).mpr
      intro e he
      have hh := List.mem_toFinset.mp he
      exact moment_small univ (tilt e) _ (mean_bounds i (mem_range.mp hi) e hh).1
        ((h i (mem_range.mp hi) e hh).trans_lt dp)
    obtain ⟨u,hu,up⟩ := (H.and (show ∀ᶠ u in 𝓝[>] (0:ℝ),0<u from self_mem_nhdsWithin)).exists
    exact ⟨u,up,fun i hi e he => hu i (mem_range.mpr hi) e (List.mem_toFinset.mpr he)⟩
  obtain ⟨a,ap,ha⟩ := pick f (fun i hi e he => (mean_bounds i hi e he).2.2.1)
  obtain ⟨l,lp,hl⟩ := pick g (fun i hi e he => (mean_bounds i hi e he).2.2.2)
  refine ⟨a,ap,l,lp,?_⟩
  intro i hi e he
  constructor
  · convert (ha i hi e he).le using 1
    apply sum_congr rfl;intro y _;unfold f;congr 2;ring
  · exact (hl i hi e he).le

#print axioms finite_prices
end
end QueryDiscount.PairCertificate
