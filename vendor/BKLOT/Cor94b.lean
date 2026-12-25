/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Cor94
public import BKLOT.Partition71

/-!
# Corollary 9.4 from degree conditions

The form of `BKLOT.cor94` used in the assembly: the neighbourhood of an apex `x` in a later part
splits along the two classes other than that of `x`; these have the same size, every vertex of one
half sees more than half of the other half, codegrees of apices are bounded and every vertex has
few apices, so that the initial potential is small. We also identify the edges handled by the
corollary: the edges of `H` between different parts.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edges of `E` between different parts of `P 0, …, P (k-1)`. -/
def crossK (P : ℕ → Finset V) (k : ℕ) (E : Finset (Sym2 V)) : Finset (Sym2 V) :=
  E.filter fun e => ∀ i < k, ¬ ∀ v ∈ e, v ∈ P i

theorem crossK_subset (P : ℕ → Finset V) (k : ℕ) (E : Finset (Sym2 V)) : crossK P k E ⊆ E :=
  filter_subset _ _

theorem toPart_subset (H : Finset (Sym2 V)) (P : ℕ → Finset V) (i : ℕ) : toPart H P i ⊆ H := by
  intro e he
  obtain ⟨x, -, he⟩ := mem_biUnion.1 he
  obtain ⟨u, hu, rfl⟩ := mem_star.1 he
  exact (mem_nbIn.1 hu).2

/-- The edges between the parts are exactly those from an earlier part to a later one. -/
theorem biUnion_toPart {H : Finset (Sym2 V)} {P : ℕ → Finset V} {k : ℕ}
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hcov : ∀ v, ∃ i < k, v ∈ P i) :
    (range k).biUnion (toPart H P) = crossK P k H := by
  ext e
  constructor
  · intro he
    obtain ⟨i, hi, he⟩ := mem_biUnion.1 he
    have hi := mem_range.1 hi
    obtain ⟨x, hx, he'⟩ := mem_biUnion.1 he
    obtain ⟨u, hu, rfl⟩ := mem_star.1 he'
    obtain ⟨i', hi', hxi'⟩ := mem_before.1 hx
    refine mem_filter.2 ⟨(mem_nbIn.1 hu).2, fun t ht hall => ?_⟩
    have hxt := hall x (Sym2.mem_mk_left _ _)
    have hut := hall u (Sym2.mem_mk_right _ _)
    have hui := (mem_filter.1 hu).1
    have h1 : t = i' := by
      by_contra h; exact disjoint_left.1 (hdisjP t ht i' (by omega) h) hxt hxi'
    have h2 : t = i := by
      by_contra h; exact disjoint_left.1 (hdisjP t ht i hi h) hut hui
    omega
  · intro he
    obtain ⟨heH, hcr⟩ := mem_filter.1 he
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨a, ha, hxa⟩ := hcov x
      obtain ⟨b, hb, hyb⟩ := hcov y
      have hab : a ≠ b := by
        rintro rfl
        exact hcr a ha fun v hv => by rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
      rcases lt_or_gt_of_ne hab with h | h
      · exact mem_biUnion.2 ⟨b, mem_range.2 hb, mem_biUnion.2 ⟨x, mem_before.2 ⟨a, h, hxa⟩,
          mem_star.2 ⟨y, mem_nbIn.2 ⟨hyb, heH⟩, rfl⟩⟩⟩
      · refine mem_biUnion.2 ⟨a, mem_range.2 ha, mem_biUnion.2 ⟨y, mem_before.2 ⟨b, h, hyb⟩,
          mem_star.2 ⟨x, mem_nbIn.2 ⟨hxa, by rwa [Sym2.eq_swap]⟩, ?_⟩⟩⟩
        exact Sym2.eq_swap

/-- **Corollary 9.4 from degree conditions.** -/
theorem cor94_bounds (part : V → Fin 3) {H : Finset (Sym2 V)} {P : ℕ → Finset V} {k s D : ℕ}
    {q : ℝ} (hq : 0 ≤ q) (hH3 : ∀ x y, s(x, y) ∈ H → part x ≠ part y)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hbal : ∀ i < k, ∀ x ∈ before P i, ∀ j j', j ≠ part x → j' ≠ part x →
      dg H x (cls part (P i) j) = dg H x (cls part (P i) j'))
    (hlink : ∀ i < k, ∀ x ∈ before P i, ∀ j, j ≠ part x → ∀ y ∈ nbIn H x (P i), part y ≠ j →
      dg H x (cls part (P i) j) + 4 * s < 2 * dg H y (nbIn H x (cls part (P i) j)))
    (hcodeg : ∀ i < k, ∀ x ∈ before P i, ∀ x' ∈ before P i, x ≠ x' →
      (codeg H x x' (P i) : ℝ) ≤ q * ((s : ℝ) + 1))
    (hback : ∀ i < k, ∀ y ∈ P i, dg H y (before P i) ≤ D)
    (hpot : ∀ i < k, (#(before P i) : ℝ) * #(P i) * (1 + q) ^ D < 2 ^ (s + 1)) :
    ∃ M : ℕ → Finset (Sym2 V), (∀ i < k, M i ⊆ H ∧ ∀ e ∈ M i, ∀ v ∈ e, v ∈ P i) ∧
      HasTriDecomp ((range k).biUnion fun i => toPart H P i ∪ M i) ∧
      ∀ i < k, ∀ y, ∀ T : Finset V, dg (M i) y T ≤ dg H y (before P i) := by
  have hloop : ∀ e ∈ H, ¬ e.IsDiag := by
    intro e he hd
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      exact hH3 a a he rfl
  have hne12 : ∀ t : Fin 3, t + 1 ≠ t + 2 := by decide
  have hne1 : ∀ t : Fin 3, t + 1 ≠ t := by decide
  have hne2 : ∀ t : Fin 3, t + 2 ≠ t := by decide
  have hcls : ∀ t u : Fin 3, u ≠ t → u = t + 1 ∨ u = t + 2 := by decide
  refine cor94 (s₁ := s) (s₂ := s) hq hloop hdisjP (fun i hi x hx => ?_)
    (fun i hi x hx x' hx' hne => (hcodeg i hi x hx x' hx' hne).trans (le_of_eq (by ring)))
    (fun i hi => lt_of_le_of_lt (pot_empty_le hq (hback i hi)) (hpot i hi))
  -- the split of the neighbourhood
  have hpN : ∀ (j : Fin 3) y, y ∈ nbIn H x (cls part (P i) j) → part y = j := fun j y hy =>
    part_of_mem_cls (mem_nbIn.1 hy).1
  have hmemP : ∀ (j : Fin 3) v, v ∈ nbIn H x (cls part (P i) j) → v ∈ nbIn H x (P i) :=
    fun j v hv => mem_nbIn.2 ⟨cls_subset _ _ _ (mem_nbIn.1 hv).1, (mem_nbIn.1 hv).2⟩
  have e1 : dg H x (cls part (P i) (part x + 1)) = #(nbIn H x (cls part (P i) (part x + 1))) := rfl
  have e2 : dg H x (cls part (P i) (part x + 2)) = #(nbIn H x (cls part (P i) (part x + 2))) := rfl
  refine ⟨nbIn H x (cls part (P i) (part x + 1)), nbIn H x (cls part (P i) (part x + 2)),
    disjoint_left.2 fun y h1 h2 => hne12 (part x) ((hpN _ y h1).symm.trans (hpN _ y h2)), ?_,
    hbal i hi x hx _ _ (hne1 _) (hne2 _), fun v hv => ?_, fun v hv => ?_⟩
  · ext y
    simp only [mem_union, mem_nbIn, cls, mem_filter]
    constructor
    · rintro (⟨⟨hy, -⟩, he⟩ | ⟨⟨hy, -⟩, he⟩) <;> exact ⟨hy, he⟩
    · rintro ⟨hy, he⟩
      rcases hcls (part x) (part y) (hH3 x y he).symm with h | h
      · exact Or.inl ⟨⟨hy, h⟩, he⟩
      · exact Or.inr ⟨⟨hy, h⟩, he⟩
  · have := hlink i hi x hx (part x + 2) (hne2 _) v (hmemP _ v hv)
      (by rw [hpN _ v hv]; exact hne12 _)
    omega
  · have := hlink i hi x hx (part x + 1) (hne1 _) v (hmemP _ v hv)
      (by rw [hpN _ v hv]; exact (hne12 _).symm)
    have hb := hbal i hi x hx _ _ (hne1 _) (hne2 _)
    omega

end BKLOT
