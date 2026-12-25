module
public import RotaHighGirth.LossPositions

/-! Initial filling in the rank-loss setting. The same grid simultaneously
has clearance for every pair of rows and columns and omission supply for
every group and relevant flat. No sampling, clearance or search hypotheses. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

variable {a : ℝ} {K : Set E} {i : Fin n} {b : ℕ} {O : Fin n → Fin n → E}

def Clear (M : Matroid E) (B P : Fin n → Finset E) (O : Fin n → Fin n → E)
    (a : ℝ) (b : ℕ) :=
  ∀ j i, ∀ K : Set E, M.closure K = K → (↑(P j) : Set E) ⊆ K → ¬ M.E ⊆ K →
    errors K ((others B P j i).map (O j)) ≤ b →
      4*a ≤ ((misses (available B P i) K).card : ℝ)

def Abundant (M : Matroid E) (B P : Fin n → Finset E) (O : Fin n → Fin n → E)
    (a : ℝ) (b : ℕ) :=
  ∀ q : Finset (Fin n), (∀ i, 3*b ≤ (q ∩ columns B P i).card) →
    ∀ j K, M.closure K = K → (↑(P j) : Set E) ⊆ K → ¬M.E ⊆ K →
      100000*a*b ≤ (((cells B P q).filter fun p => O p.2 p.1 ∉ K).card:ℝ)

theorem Frozen.fill (h : Frozen M B P k a) (rk : M.eRank = n)
    (r : Bounds n k a b) :
    ∃ O, Filled B P O ∧ Clear M B P O a b ∧ Abundant M B P O a b := by
  obtain ⟨O,initial⟩ := h.initial
  have filled : Filled B P O := initial
  let tests (y : Fin n × Fin n) := h.makeTest r (O:=O) (fun i => (initial i).2) y.1 y.2
  have sz : (Fintype.card (Fin n × Fin n) : ℝ) ≤ (n:ℝ)^2 := by simp [sq]
  obtain ⟨σ,clear,supply⟩ := initialSupply (b:=b) (h.params rk r) tests
    (assigned B P O) filled.valid (r.risk _ sz)
  refine ⟨shuffled O σ,filled.shuffle σ,?_,?_⟩
  · intro j i
    exact clear (j,i)
  intro q slots j K cl inc pr
  have enough := supply q K cl (fun i => by rw [filled.slots]; exact slots i)
    (h.cover j K cl inc pr)
  rwa [filled.groupCount] at enough

/-- Parts G.2 and G.3 assembled. Fixed cells are stored in the sets
P j. The remaining entries are indexed by the vacant positions of O.
The proof needs only the rank-loss assumptions and an explicit coarse
threshold on the natural logarithm of the rank. -/
theorem initialGridOfBounds (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (loss : ∀ A ⊆ univ.biUnion B, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A)
    (pos : 1 ≤ k) (large : 10^6*k^2 ≤ n) (bounds : Bounds n k (scale n k) (block (scale n k))) :
    ∃ P O, Frozen M B P k (scale n k) ∧ Filled B P O ∧
      Clear M B P O (scale n k) (block (scale n k)) ∧
      Abundant M B P O (scale n k) (block (scale n k)) := by
  obtain ⟨P,sub,ind,dist,single,cap,many,omitBound⟩ :=
    frozenColumns rk rows sep loss pos large
  have same : univ.biUnion (available B P) = univ.biUnion B \ univ.biUnion P := by
    ext x
    simp [available,exists_and_right]
  have h : Frozen M B P k (scale n k) := by
    refine ⟨fun i => baseSize rk (rows i),sep,loss,sub,ind,dist,single,cap,many,?_⟩
    intro j H cl inc pr
    rw [same]
    exact (omitBound j H cl inc pr).2
  obtain ⟨O,f,c,g⟩ := h.fill rk bounds
  exact ⟨P,O,h,f,c,g⟩

theorem initialGrid (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (loss : ∀ A ⊆ univ.biUnion B, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A)
    (pos : 1 ≤ k) (large : 10^6*k^2 ≤ n) (big : (10:ℝ)^20 ≤ Real.log n) :
    ∃ P O, Frozen M B P k (scale n k) ∧ Filled B P O ∧
      Clear M B P O (scale n k) (block (scale n k)) ∧
      Abundant M B P O (scale n k) (block (scale n k)) := by
  exact initialGridOfBounds rk rows sep loss pos large (parameters pos large big)

end RotaHighGirth.Growing.Loss
