module
public import RotaHighGirth.GrowingConservation
public import RotaHighGirth.GrowingSparse

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open RotaSmallExcess

/-- Finish the grid from the deletion tests alone. Supply, demand and
column frequencies are derived from the partially filled rows. -/
theorem PartialRows.finishTests (h : PartialRows B R S O L)
    (ext : TriangleThreshold N) (large : 2*N ≤ n) (rk : M.eRank = n)
    (dense : DenseRemainder R S H) (ind : ∀ j, M.Indep (S j))
    (tests : ∀ Y ⊆ H, (∑ j, (n - rank M ((H \ Y) ∪ S j))) ≤ ∑ e ∈ Y, freq R e) :
    ∃ G, Proper B G ∧ (∀ j, M.IsBase (cols G j)) ∧ Keeps L O G := by
  obtain ⟨Q,part,ok⟩ := allocate rk ind (pool R) label (poolLabels dense.inside)
    h.poolSize (by intro Y sub; rw [poolSupply]; exact tests Y sub)
  exact h.realize ext large rk dense part ok

theorem PartialRows.ground (h : PartialRows B R S O L)
    (rows : ∀ i, M.IsBase (B i)) (j : Fin n) : (S j : Set E) ⊆ M.E := by
  intro x hx
  rw [h.col] at hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  apply (rows i).subset_ground
  rw [h.row]
  exact mem_union_left _ (mem_image.mpr ⟨j,mem_taken.mpr hi,rfl⟩)

variable {G W : Finset E} {q s l J t : ℕ} {A : Fin s → Set E} {V : Fin n → Finset E}
variable {r a : Fin n → ℕ} {δ z₀ zI : ℝ}

/-- Finish from the deletion guarantees of the permuted exceptional row.
The only external graph input has a checked proof in GrowingExact. -/
theorem PartialRows.afterPermutation (h : PartialRows B R S O L)
    (ext : TriangleThreshold N) (large : 2*N ≤ n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (width : 2*k ≤ n)
    (dense : DenseRemainder R S H) (groundH : (H : Set E) ⊆ M.E)
    {π : Fin s ≃ ↥W}
    (wins : ∀ Z ⊆ G, Z.card ≤ 2*k → q*Z.card ≤ (scored (success M G Z W A) π).card)
    (slots : Fin s → Fin n) (inj : Function.Injective slots)
    (held : ∀ u, insert (π u : E) (A u) ⊆ (↑(S (slots u) ∪ V (slots u)) : Set E))
    (saving : (δ+(t:ℝ)/n)*n ≤ q)
    (g : G ⊆ H) (v : ∀ j, V j ⊆ H)
    (span : ∀ j, M.Spanning (↑(G ∪ S j ∪ V j) : Set E))
    (apart : ∀ j, Disjoint (V j) G)
    (available : ∀ e ∈ H, freq V e ≤ freq R e)
    (extra : ∀ j, (H ∪ S j).card = n + (r j + a j))
    (placed : ∀ j, (H ∩ S j).card ≤ t)
    (budget : Budget k l J t δ z₀ zI (fun j => r j) (fun j => a j))
    (lower : ∀ e ∈ H, (1-δ-(t:ℝ)/n)*n ≤ freq R e) :
    ∃ F, Proper B F ∧ (∀ j, M.IsBase (cols F j)) ∧ Keeps L O F := by
  have ground (j : Fin n) : (↑(H ∪ S j) : Set E) ⊆ M.E := by
    rw [coe_union]
    exact Set.union_subset groundH (h.ground rows j)
  have ind (j : Fin n) := smallIndep hg (h.ground rows j) (by have := dense.columns j; omega)
  obtain ⟨Q,part,ok⟩ := completeAfterPermutation wins slots inj held saving rk hg ground ind
    (poolLabels dense.inside) h.poolSize g v span (fun _ hy => virtualBound apart available hy)
    extra placed budget (fun _ hx => supplyLower lower hx) (fun _ _ => h.supplyUpper _)
  exact h.realize ext large rk dense part ok

end RotaHighGirth.Growing
