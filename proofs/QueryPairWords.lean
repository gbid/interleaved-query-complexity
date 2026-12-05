import QueryPairLimit
import QueryReliabilityProject
namespace QueryDiscount.PairCertificate
open Finset
open scoped BigOperators
noncomputable section

def rows {m : ℕ} (x : Fin m→Atom) (j : Fin m) (i : Fin 2) := if i=0 then (x j).1 else (x j).2
def word {m n} (x : Fin m→Atom) : Fin n→Fin 4 := Cert.word (rows x) 0
def readQuery {m n : ℕ} (q : Fin n×Fin 4) : Bool⊕(Fin m×Ask) :=
  if h : q.1.val<m*2 then
    let j := finProdFinEquiv.symm (⟨q.1.val,h⟩ : Fin (m*2))
    .inr (j.1,decide (j.2≠0),q.2)
  else .inl (eqProbe q.2 0)
def readOutput {m n : ℕ} (h : m*2≤n) (z : Fin n→Fin 3) (j : Fin m) : Out :=
  (z (Cert.idx h j 0),z (Cert.idx h j 1))
def letterTest {n : ℕ} (q : Fin n×Fin 4) (x : Fin n→Fin 4) := eqProbe q.2 (x q.1)
def wordLoss {n : ℕ} (T : Tree (Fin n×Fin 4) (Fin n→Fin 3)) (x : Fin n→Fin 4) : ℝ :=
  if T.output letterTest x=fun i => result (x i) then 0 else 1

theorem read_ok {n m} (h : m*2≤n) (T : Tree (Fin n×Fin 4) (Fin n→Fin 3)) (x : Fin m→Atom) :
    let U := Cert.project (readQuery (m:=m)) (readOutput h) T
    U.depth (copies model (Fin m)).test x≤T.depth letterTest (word x) ∧
    wrong U x ≤wordLoss T (word x) := by
  let U := Cert.project (readQuery (m:=m)) (readOutput h) T
  have sim := Cert.project_ok T (readQuery (m:=m)) (readOutput h) letterTest (copies model (Fin m)).test
    (word x) x (by
      intro q;by_cases s : q.1.val<m*2
      · simp only [readQuery,s,↓reduceDIte,Sum.elim_inr,letterTest,word,Cert.word,rows]
        change (if decide (_≠0) then decide (_=_) else decide (_=_))=eqProbe _ (if _=0 then _ else _)
        split_ifs <;> simp_all [eqProbe]
      · simp [readQuery,letterTest,word,Cert.word,s])
  refine ⟨sim.2,?_⟩
  by_cases good : T.output letterTest (word x)=fun i => result (word x i)
  · have eq : U.output (copies model (Fin m)).test x=fun i => answer (x i) := by
      rw [show U.output _ x=_ from sim.1,good]
      funext i; simp [readOutput,word,Cert.word_idx,rows,answer]
    change wrong U x ≤wordLoss T (word x)
    simp only [wrong,eq,wordLoss,good,ite_true,le_refl]
  · simp only [wordLoss,good,ite_false,wrong]
    split <;> norm_num

/-- At every sufficiently large ordinary length, a physical raw word forces
an error under every private randomized program of the stated hard cap. -/
theorem worst_words :
    ∃N:ℕ,∀n≥N,∀A : Lottery (Fin n×Fin 4) (Fin n→Fin 3),
      (∀i∈A.coins,∀x,(A.policy i).depth letterTest x≤⌊(9931/5000:ℝ)*n⌋₊) →
      ∃x : Fin n→Fin 4,(319/80000:ℝ)*Real.exp (-(9761/200000:ℝ)*n)≤A.mean (fun T => wordLoss T x) := by
  classical
  obtain ⟨N,H⟩ := eventual_hard_word
  refine ⟨2*N,?_⟩
  intro n hn A cap
  let m := n/2
  have size : m*2≤n := Nat.div_mul_le_self n 2
  let P (T : Tree (Fin n×Fin 4) (Fin n→Fin 3)) := Cert.project (readQuery (m:=m)) (readOutput size) T
  let B : Lottery (Fin m×Ask) (Fin m→Out) := ⟨A.Coin,A.coins,A.prob,A.nonneg,A.normalized,fun i => P (A.policy i)⟩
  have top : (n:ℝ)≤2*m+1 := by exact_mod_cast (show n≤2*m+1 by dsimp [m];omega)
  have bd := (Nat.floor_le (show 0≤(9931/5000:ℝ)*n by positivity)).trans
    (mul_le_mul_of_nonneg_left top (by norm_num : 0≤(9931/5000:ℝ)))
  obtain ⟨x,hx⟩ := H m (by dsimp [m];omega) _ bd B
    (fun i hi x => ((read_ok size (A.policy i) x).1).trans (cap i hi _))
  refine ⟨word x,le_trans ?_ (hx.trans ?_)⟩
  · apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply Real.exp_le_exp.mpr
    have sz : (m:ℝ)*2≤n := by exact_mod_cast size
    linarith
  · exact A.mono (fun T => wrong (P T) x) (fun T => wordLoss T (word x)) (fun i _ => (read_ok size (A.policy i) x).2)
theorem separation :
    (∀p : Cert.Law (Fin 4),∀n : ℕ, ∃T : Tree (Fin n×Fin 4) (Fin n→Fin 3),
      (∀x,T.depth letterTest x≤⌊(9931/5000:ℝ)*n⌋₊) ∧
      (∑x : Fin n→Fin 4,(∏i,p.p (x i))*wordLoss T x)≤Real.exp (-(489/10000:ℝ)*n)) ∧
    ∃N:ℕ,∀n≥N,∀A : Lottery (Fin n×Fin 4) (Fin n→Fin 3),
      (∀i∈A.coins,∀x,(A.policy i).depth letterTest x≤⌊(9931/5000:ℝ)*n⌋₊) →
      ∃x : Fin n→Fin 4,(319/80000:ℝ)*Real.exp (-(9761/200000:ℝ)*n)≤A.mean (fun T => wordLoss T x) := by
  exact ⟨known,worst_words⟩
#print axioms worst_words
#print axioms separation
end
end QueryDiscount.PairCertificate
