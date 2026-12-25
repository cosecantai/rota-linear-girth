module

public import RotaHighGirth.Bounded

@[expose] public section
namespace RotaHighGirth.Growing
open Finset

/-- Total number of new column memberships relative to the reference grid. -/
def distance {n : ℕ} {E : Type*} [DecidableEq E] (G₀ G : Fin n → Fin n → E) : ℕ :=
  ∑ j, (cols G j \ cols G₀ j).card

end RotaHighGirth.Growing
