module
public import RotaHighGirth.FFinite
public import RotaHighGirth.FArrange
public import RotaHighGirth.FSearch

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation RotaSmallExcess
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n m t N : ℕ}
variable {B : Fin n → Finset E} {H : Finset E}


variable {k : ℕ}

theorem makePlacement [Fintype E] (large : 10^10 ≤ n) (rk : M.eRank = n)
    (hg : ∀ X : Finset E, X.card + k ≤ n → M.Indep X)
    (kk : 10^10*k ≤ n) : PlacementStep M n k := by
  intro m t dim A D H tp tk rows ex small light rare deficit
  have law : RankLaw (rank M) := by
    have eq : rank M = occRank M id := by
      funext S
      simp [rank,occRank]
    rw [eq]
    exact occRank_law M id
  have pack {U : Finset E} (row : M.IsBase U) : rank M U = n ∧ U.card = n := by
    have sz := baseSize rk row
    exact ⟨(rank_indep.mpr row.indep).trans sz,sz⟩
  have full : rank M univ = n := by
    have lo := law.mono (subset_univ (D ⟨0,tp⟩))
    have up := M.eRk_le_eRank (↑(univ : Finset E) : Set E)
    rw [← rankCast,rk] at up
    exact le_antisymm (ENat.natCast_le_natCast.mp up)
      ((pack (ex ⟨0,tp⟩)).1.symm.le.trans lo)
  have girth (X : Finset E) (le : X.card + (k+t) ≤ n) : rank M X = X.card :=
    rank_indep.mpr (hg X (by omega))
  apply arrangeTermination law full dim tp (by omega : t ≤ k+t) (by omega)
    (fun i => pack (rows i)) (fun i => pack (ex i)) girth light deficit
  exact fixedEntrySearch dim (by omega : 0 < n/10^6) (by omega) (by omega)
    (by omega) (by omega) (by omega) rk rows ex girth small rare

theorem finiteConcentrated [Fintype E] (ext : TriangleThreshold N) (high : 2*N ≤ n)
    (large : 10^10 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : ∀ X : Finset E, X.card + k ≤ n → M.Indep X)
    (kk : 10^10*k ≤ n) (size : H.card ≤ n)
    (cost : 10^25 * (∑ i, (B i \ H).card) ≤ n^2) : Full M B := by
  have hn : n ≤ (univ : Finset E).card :=
    (baseSize rk (rows ⟨0,by omega⟩)).symm.le.trans (card_le_univ _)
  obtain ⟨U,sub,_,sz⟩ := exists_subsuperset_card_eq (subset_univ H) size hn
  apply concentratedRecovery ext high large rk rows kk U sz _ (makePlacement large rk hg kk)
  exact le_trans (Nat.mul_le_mul_left _ (sum_le_sum fun i _ =>
    card_le_card (sdiff_subset_sdiff (Subset.refl (B i)) sub))) cost

/-- Part F. A small *total* number of departures from a reference
set is sufficient, with no per-row or frequency restriction. -/
theorem concentratedLinearGrid :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, 10^10*k ≤ n →
    ∀ {E : Type*} [DecidableEq E] (M : Matroid E) (B : Fin n → Finset E)
      (K : Finset (Set E)),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard) →
    K.card ≤ n →
    10^25 * (∑ i, ((B i).image (fun x => M.closure {x}) \ K).card) ≤ n^2 →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  refine ⟨max (2*N) (10^10),?_⟩
  intro n large k kk E inst M B K rk rows hg sz cost
  obtain ⟨P,A,H,nr,nb,girth,size,comp,lift⟩ := representativeCost (by omega) rk rows hg K
  obtain ⟨Q,D,U,qr,db,ind,usize,lim,back⟩ := finiteLabels (by omega) nr nb girth H
  have full := finiteConcentrated ext (by omega) (by omega) qr db ind kk
    (usize.trans (size.trans sz)) (le_trans (Nat.mul_le_mul_left _
      (sum_le_sum fun i _ => (lim i).trans (comp i))) cost)
  obtain ⟨G,pg,base⟩ := lift (back full)
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing
