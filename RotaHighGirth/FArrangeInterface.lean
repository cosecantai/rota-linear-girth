module
public import RotaHighGirth.GrowingCrossing
public import RotaHighGirth.Capacity

/-! Part F, section 2. Interface between the exceptional row permutations
and the search with fixed entries in every column. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset RotaAllocation RotaRectangular
open scoped Classical

def FixedSearch {E : Type*} [DecidableEq E] {m n t : ℕ}
    (ρ : Finset E → ℕ) (B : Fin m → Finset E) (D : Fin t → Finset E)
    (K : ℕ) (Goal : Prop) : Prop :=
  ∀ X : Fin t → Fin n → E,
    (∀ i, Function.Injective (X i) ∧ univ.image (X i) = D i) →
    (∀ j, Function.Injective fun i => X i j) →
    (∀ j, ρ (univ.image fun i => X i j) = t) →
    Goal ∨ ∃ (U : Fin m → Finset E) (F : Fin n → Finset E),
      (∀ i, U i ⊆ B i) ∧
      (∀ x ∈ univ.biUnion U, (univ.filter fun j => x ∉ F j).card ≤ n/4) ∧
      (∀ j, n ≤ 2*(univ.filter fun i => U i ⊆ F j).card) ∧
      (∀ j, (univ.image fun i => X i j) ⊆ F j) ∧
      (∑ j, ρ (F j) < ∑ i, (U i).card + n*t) ∧
      ∀ j, n ≤ ρ (F j) + 2*K

end RotaHighGirth.Growing
