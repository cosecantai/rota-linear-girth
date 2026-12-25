module
public import RotaHighGirth.EMain
public import RotaHighGirth.EImproveLight
public import RotaHighGirth.ELabels
public import RotaHighGirth.ESpreadExecute

/-! The main linear girth theorem, first for circuits and then for the
exact independence test on used parallel classes. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid ESpread RotaSmallExcess
open scoped Classical
universe u

theorem spreadInputs (H : ℕ) : Interfaces.{u} H := by
  constructor
  · intro E inst fin n b B O G₀ L big nn exp bases spread small pres ini
    exact installation big nn exp bases spread small pres ini
      (fun v => density big nn bases spread small pres v) improveLight
  intro E inst fin n b k A C M B O V L big nn _ rk rows hg spread small pres ini ka few close
  rw [sq] at close
  exact groupedMoves rk rows hg big nn ka few close
    (density big nn (fun i => baseSize rk (rows i)) spread small pres ini)

theorem linearGirthCircuits :
    ∃ d N₀ : ℕ, 0 < d ∧ ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, d*k ≤ n →
    ∀ {E : Type u} [DecidableEq E] (M : Matroid E) (B : Fin n → Finset E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard) →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) :=
  ESpread.linearGirthGrid (spreadInputs.{u} (10^200)) le_rfl

/-- Part F, Section 1. There is no multiplicity restriction on used classes.
The grid is indexed first by column, then by original row. -/
theorem linearGirthGrid :
    ∃ d N₀ : ℕ, 0 < d ∧ ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, d*k ≤ n →
    ∀ {E : Type u} [DecidableEq E] (M : Matroid E) (B : Fin n → Finset E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ S : Finset E, S ⊆ univ.biUnion B → S.card = n-k →
      Set.InjOn (fun e => M.closure {e}) S → M.Indep S) →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨d,N,pos,grid⟩ := linearGirthCircuits.{u}
  refine ⟨d,max N 1,pos,?_⟩
  intro n hn k kn E inst M B rk rows test
  exact grid n (by omega) k kn M B rk rows (exactSizeTest (by omega) rk rows test)

end RotaHighGirth.Growing
