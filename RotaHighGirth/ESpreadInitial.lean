module
public import RotaHighGirth.GrowingLightReserve

/-! The simultaneous initial array properties in Part E §2. -/

@[expose] public section
namespace RotaHighGirth.Growing.ESpread
open Finset
variable {E : Type*} [DecidableEq E] {n : ℕ}

structure Initial (B : Fin n → Finset E) (G : Fin n → Fin n → E)
    (h l t u : ℕ) : Prop where
  proper : Proper B G
  reserve : ∀ i x y, freq B x+h ≤ n → freq B y+h ≤ n →
    l ≤ (univ.filter fun j => x ∉ cols G j ∧ y ∉ cols G j ∧ freq B (G j i)+h ≤ n).card
  mixing : ∀ R C : Finset (Fin n), t ≤ R.card → t ≤ C.card →
    u*n ≤ ∑ j ∈ C, (R.filter fun i => freq B (G j i)+h ≤ n).card

end RotaHighGirth.Growing.ESpread
