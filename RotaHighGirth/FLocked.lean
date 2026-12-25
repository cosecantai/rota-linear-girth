module
public import RotaHighGirth.GrowingEveryRow

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation RotaSmallExcess
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n m t N : ℕ}
variable {B : Fin n → Finset E} {H : Finset E}

/-- Exceptional occurrences and nonheavy regular occurrences must stay in place. -/
def LockedPartition (M : Matroid E) (B : Fin n → Finset E) (H : Finset E) (m : ℕ) : Prop :=
  ∃ Q : Fin n → Finset (Occ n E), Partition (pool B) Q ∧
    ∀ j, Set.InjOn (label (n := n) (E := E)) ↑(Q j) ∧
      M.IsBase (↑((Q j).image label) : Set E) ∧
      Set.InjOn (fun a : Occ n E => a.1) ↑((Q j).filter fun a => m ≤ a.1.val ∨ label a ∉ H) ∧
      ((Q j).filter fun a => m ≤ a.1.val ∨ label a ∉ H).card ≤ n/100

end RotaHighGirth.Growing
