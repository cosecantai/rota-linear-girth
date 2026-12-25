module
public import RotaHighGirth.GrowingAsymptotic
public import RotaHighGirth.GrowingDichotomy

/-! Exact basis grids with a growing girth deficit and arbitrary overlap. -/

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid Filter Asymptotics

/-- A uniform rank threshold and a sufficient inequality for the deficit.
The threshold is existential because of the graph decomposition input. -/
theorem uniformOverlapGrid :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, 1 ≤ k →
    10^146*(k:ℝ)^5*(Real.log n)^8 ≤ n →
    ∀ {E : Type*} [DecidableEq E]
      (M : Matroid E) (B : Fin n → Finset E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard) →
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  have logs : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  obtain ⟨D,log⟩ := eventually_atTop.1 logs
  refine ⟨max D (max (2*N) (10^100)),?_⟩
  intro n large k hk bound E inst M B rk rows hg
  obtain ⟨b,h,pos,_,le,power,scale,cover,narrow,high,slow⟩ :=
    spreadThresholds (by omega) hk (log n (by omega)) bound
  exact arbitraryGrid ext (by omega) (by omega) rk rows hg hk pos le power
    scale cover narrow high slow

/-- Rota's basis conjecture for arbitrary overlaps and girth deficit k
with k^5 (log n)^8 = o(n). Girth is tested only on the used parallel
classes. Each output row uses exactly its original representatives. -/
theorem arbitraryOverlapGrid (k : ℕ → ℕ)
    (pos : ∀ᶠ n in atTop, 1 ≤ k n)
    (growth : (fun n => (k n : ℝ)^5 * (Real.log n)^8) =o[atTop] (fun n => (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type*} [DecidableEq E]
      (M : Matroid E) (B : Fin n → Finset E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k n+1 : ℕ) ≤ C.encard) →
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  filter_upwards [eventually_ge_atTop (2*N),eventually_ge_atTop (10^100 : ℕ),pos,
    eventuallySpreadThresholds k pos growth] with n large floor hk witnesses
  intro E inst M B rk rows hg
  obtain ⟨b,h,pb,_,le,power,scale,cover,narrow,high,slow⟩ := witnesses
  exact arbitraryGrid ext large floor rk rows hg hk pb le power scale cover narrow high slow

end RotaHighGirth.Growing
