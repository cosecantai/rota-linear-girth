module
public import RotaHighGirth.GrowingOptimal

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k P c : ℕ}
variable {B S : Fin n → Finset E} {F : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)} {j : Fin n}

/-- Part E, §6. The supply for j excludes every prescribed cell in
its row and every label already committed from that row. -/
structure ExteriorSupply (M : Matroid E) (B : Fin n → Finset E)
    (O : Fin n → Fin n → E) (L : Fin n → Finset (Fin n))
    (k P c : ℕ) (j : Fin n) (F : Finset E) (S : Fin n → Finset E) : Prop where
  inside : ∀ i, S i ⊆ B i ∩ F
  free : ∀ i, ∀ x ∈ S i, i ∉ L j ∧ ∀ l, i ∈ L l → O l i ≠ x
  span : rank M (F ∪ (L j).image (O j)) = n
  robust : ∀ J ⊆ F, rank M J < rank M F → n-k ≤ rank M J →
    P*n*(rank M F-rank M J) ≤ ∑ i, (S i \ J).card
  spread : ∀ J : Finset E, J.card ≤ n → c*n ≤ ∑ i, (S i \ J).card

end RotaHighGirth.Growing
