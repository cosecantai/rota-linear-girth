module

public import RotaHighGirth.GrowingBridge
public import RotaHighGirth.GrowingRepair

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v w : Fin n}
variable {L : Fin n → Finset (Fin n)} {S : Finset (Fin n)} {x y : E}

/-- Variable girth deficit and bounded label frequency. All ingredients,
including the rectangular projection and the completion of locked cells, are
proved in this project. -/
theorem bounded (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (hk : 1 ≤ k) (scale : 100000*k*k ≤ n)
    (cap : ∀ e, 20 * freq B e ≤ 9*n) : Full M B := by
  have := Nat.mul_le_mul_left (100000*k) hk
  apply viaPlacement rk rows hg hk scale cap
  intro A L hr hl lim inj
  exact repair hr (fun i => baseSize rk (rows i)) hl lim inj cap (by omega) (by omega)

/-- Expanded statement. A square array of prescribed bases can be made into
basis columns if the girth is at least n−k+1, n ≥ 100000 k², and each label
occurs in at most 45% of the input bases. -/
theorem boundedGrid (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (girth : ∀ C : Set E, M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard)
    (hk : 1 ≤ k) (scale : 100000*k*k ≤ n)
    (cap : ∀ e, 20 * (univ.filter fun i => e ∈ B i).card ≤ 9*n) :
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨G,pg,base⟩ := bounded rk rows girth hk scale cap
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing
