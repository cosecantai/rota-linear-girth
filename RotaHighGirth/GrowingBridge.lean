module

public import RotaHighGirth.GrowingFinish
public import RotaHighGirth.GrowingReserve

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v w : Fin n}
variable {L : Fin n → Finset (Fin n)} {S : Finset (Fin n)} {x y : E}

/-- Precise interface between placement of projected entries and switching.
The extension operation must preserve only the specified cells. -/
def CanFill (B : Fin n → Finset E) (k : ℕ) : Prop :=
  ∀ (O : Fin n → Fin n → E) (L : Fin n → Finset (Fin n)),
    (∀ i, univ.image (fun j => O j i) = B i) →
    (∀ j, (L j).card ≤ k) → (∀ i, (univ.filter fun j => i ∈ L j).card ≤ k) →
    (∀ j, Set.InjOn (O j) ↑(L j)) → ∃ G, Proper B G ∧ Keeps L O G

/-- The bounded-frequency projection and switching argument.
The extension property is supplied separately by a row repair theorem. -/
theorem viaPlacement (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (hk : 1 ≤ k) (scale : 100000*k*k ≤ n)
    (cap : ∀ e, 20 * freq B e ≤ 9*n) (fill : CanFill B k) : Full M B := by
  have wk := Nat.mul_le_mul_left (100000*k) hk
  obtain ⟨F,_,large,dense⟩ := denseCore rk rows hg hk (fun e => by have := cap e; omega)
  obtain ⟨A,L,hA,hL,hrow,hl,sp⟩ := reserve rk rows hk (by omega) large
  obtain ⟨O,pg,keep⟩ := fill A L hA hL hrow hl
  apply finish rk rows hg hk scale (fun e _ => cap e) pg hL
  intro j H closed small incl
  have minor : (↑((L j).image (A j)) : Set E) ∪ F ⊆ H := by
    apply Set.union_subset _ (dense H closed small)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    rw [← keep j hi]
    exact incl (mem_image_of_mem _ hi)
  exact (sp j).trans ((M.closure_subset_closure minor).trans closed.subset)

end RotaHighGirth.Growing
