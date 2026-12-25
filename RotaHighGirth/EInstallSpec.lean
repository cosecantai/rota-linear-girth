module
public import RotaHighGirth.ESpreadInitial
public import RotaHighGirth.ERepairMoves
public import RotaHighGirth.GrowingPartial

/-! Hypotheses for installing the permanent prescriptions in Part E §3. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}

structure Prescriptions (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (b h : ℕ) : Prop where
  col : ∀ j, Set.InjOn (O j) (L j)
  row : ∀ i, Set.InjOn (fun j => O j i) (taken L i)
  inside : ∀ j, ∀ i ∈ L j, O j i ∈ B i
  width : ∀ j, (L j).card ≤ b
  height : ∀ i, (taken L i).card ≤ b
  heavy : ∀ x, n < freq B x+h → freq (fun j => (L j).image (O j)) x ≤ h ∨
    freq (fun j => (L j).image (O j)) x = freq B x

end RotaHighGirth.Growing.ESpread
