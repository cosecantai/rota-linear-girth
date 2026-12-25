/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegLocal
public import BKLOT.Units

/-!
# The family of degree transfer gadgets (Lemma 10.9 and Proposition 10.10 of BKLOT)

For all parts `a < b`, every class `j` and every ordered edge `(x, z)` of the rook graph on the cell
`P a ∩ V_j`, there is one gadget `θ(D_{x,z})` (for the transfer of a unit of `d(·, P_b ∩ V_{j+1}) -
d(·, P_b ∩ V_{j+2})` from `x` to `z`). A vertex is a root of at most `2k(2(c/q) + q + 1)` gadgets,
where `c` bounds the cell sizes, and there are at most `3k²c(2(c/q) + q + 1)` gadgets.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The rook adjacency inside a cell. -/
def rookAdj (C : Finset W) (q : ℕ) (x z : W) : Prop :=
  x ∈ C ∧ z ∈ C ∧ x ≠ z ∧ (rRow C q x = rRow C q z ∨ rCol C q x = rCol C q z)

open Classical in
/-- The gadgets: parts `a < b`, a class `j` and an ordered rook edge `(x, z)` of `P a ∩ V_j`. -/
noncomputable def specs (part : W → Fin 3) (P : ℕ → Finset W) (k q : ℕ) :
    Finset (ℕ × ℕ × Fin 3 × W × W) :=
  (range k ×ˢ range k ×ˢ univ ×ˢ univ ×ˢ univ).filter fun t =>
    t.1 < t.2.1 ∧ rookAdj (cls part (P t.1) t.2.2.1) q t.2.2.2.1 t.2.2.2.2

theorem mem_specs {part : W → Fin 3} {P : ℕ → Finset W} {k q : ℕ} {t : ℕ × ℕ × Fin 3 × W × W} :
    t ∈ specs part P k q ↔ t.1 < t.2.1 ∧ t.2.1 < k ∧
      rookAdj (cls part (P t.1) t.2.2.1) q t.2.2.2.1 t.2.2.2.2 := by
  classical
  simp only [specs, mem_filter, mem_product, mem_range, mem_univ, and_true]
  constructor
  · rintro ⟨⟨-, h2⟩, h3, h4⟩; exact ⟨h3, h2, h4⟩
  · rintro ⟨h3, h2, h4⟩; exact ⟨⟨by omega, h2⟩, h3, h4⟩

open Classical in
/-- The rook neighbours of a vertex of a cell. -/
theorem card_rook_nbrs {C : Finset W} {q : ℕ} (hq : 0 < q) (x : W) {cm : ℕ} (hC : #C ≤ cm) :
    #(univ.filter fun z => rookAdj C q x z) ≤ 2 * (cm / q) + q + 1 := by
  classical
  have hsub : (univ.filter fun z => rookAdj C q x z) ⊆
      (C.filter fun z => rRow C q z = rRow C q x) ∪ (C.filter fun z => rCol C q z = rCol C q x) := by
    intro z hz
    obtain ⟨-, hz'⟩ := mem_filter.1 hz
    obtain ⟨-, hzC, -, h⟩ := hz'
    rcases h with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨hzC, h.symm⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hzC, h.symm⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 := card_row (C := C) hq (rRow C q x)
  have h2 := card_col (C := C) hq (rCol C q x)
  have h3 : #C / q ≤ cm / q := Nat.div_le_div_right hC
  omega

end BKLOT
