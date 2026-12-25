module

public import RotaHighGirth.GrowingAssembly

@[expose] public section
namespace RotaHighGirth.Growing
open Finset
variable {E : Type*} [DecidableEq E] {n : ℕ}

/-- Columns whose cell in row i is already fixed. -/
def taken (L : Fin n → Finset (Fin n)) (i : Fin n) : Finset (Fin n) :=
  univ.filter fun j => i ∈ L j

@[simp] theorem mem_taken {L : Fin n → Finset (Fin n)} {i j : Fin n} :
    j ∈ taken L i ↔ i ∈ L j := by simp [taken]

/-- The locked cells of O in column j realize S j without collisions.
The remaining entries of row i are exactly R i. -/
structure PartialRows (B R S : Fin n → Finset E) (O : Fin n → Fin n → E)
    (L : Fin n → Finset (Fin n)) : Prop where
  col : ∀ j, S j = (L j).image (O j)
  inj : ∀ j, Set.InjOn (O j) (L j)
  row : ∀ i, B i = (taken L i).image (fun j => O j i) ∪ R i
  sizes : ∀ i, (taken L i).card + (R i).card = n
  bases : ∀ i, (B i).card = n

end RotaHighGirth.Growing
