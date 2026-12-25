/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma91

/-!
# Corollary 9.4 of BKLOT, for triangles: covering the edges between the parts

Let `P 0, …, P (k-1)` be pairwise disjoint parts. Applying Lemma 9.1 and Corollary 9.3 to each part
`P i`, with the vertices of the earlier parts `P_{<i}` as apices, gives matchings `M i` inside the
parts such that the edges of `H` between different parts together with the matchings decompose
into triangles, and every vertex `y` of `P i` meets at most `d_H(y, P_{<i})` edges of `M i`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {V : Type*} [DecidableEq V]

/-- The vertices of the parts before `i`. -/
def before (P : ℕ → Finset V) (i : ℕ) : Finset V := (range i).biUnion P

/-- The edges of `H` from the parts before `i` to `P i`. -/
def toPart (H : Finset (Sym2 V)) (P : ℕ → Finset V) (i : ℕ) : Finset (Sym2 V) :=
  (before P i).biUnion fun x => star x (nbIn H x (P i))

theorem mem_before {P : ℕ → Finset V} {i : ℕ} {x : V} : x ∈ before P i ↔ ∃ i' < i, x ∈ P i' := by
  simp [before]

/-- **Corollary 9.4 for triangles.** -/
theorem cor94 {H : Finset (Sym2 V)} {P : ℕ → Finset V} {k : ℕ} {q : ℝ} {s₁ s₂ : ℕ} (hq : 0 ≤ q)
    (hloop : ∀ e ∈ H, ¬ e.IsDiag)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hsplit : ∀ i < k, ∀ x ∈ before P i, ∃ N₁ N₂ : Finset V, Disjoint N₁ N₂ ∧
      N₁ ∪ N₂ = nbIn H x (P i) ∧ #N₁ = #N₂ ∧
      (∀ v ∈ N₁, #N₂ + 2 * (s₁ + s₂) < 2 * dg H v N₂) ∧
      (∀ v ∈ N₂, #N₁ + 2 * (s₁ + s₂) < 2 * dg H v N₁))
    (hcodeg : ∀ i < k, ∀ x ∈ before P i, ∀ x' ∈ before P i, x ≠ x' →
      (codeg H x x' (P i) : ℝ) ≤ q * ((s₂ : ℝ) + 1))
    (hpot : ∀ i < k, pot H (P i) q ∅ (before P i) < 2 ^ (s₁ + 1)) :
    ∃ M : ℕ → Finset (Sym2 V), (∀ i < k, M i ⊆ H ∧ ∀ e ∈ M i, ∀ v ∈ e, v ∈ P i) ∧
      HasTriDecomp ((range k).biUnion fun i => toPart H P i ∪ M i) ∧
      ∀ i < k, ∀ y, ∀ T : Finset V, dg (M i) y T ≤ dg H y (before P i) := by
  classical
  -- the matchings of each part
  have hex : ∀ i, ∃ fx : V → V → V, i < k →
      (∀ x ∈ before P i, IsPartner H (nbIn H x (P i)) (fx x)) ∧
      ∀ x ∈ before P i, ∀ x' ∈ before P i, x ≠ x' →
        Disjoint (pairEdges (nbIn H x (P i)) (fx x)) (pairEdges (nbIn H x' (P i)) (fx x')) := by
    intro i
    by_cases hi : i < k
    · obtain ⟨fx, h1, h2⟩ := lemma91 hq (hsplit i hi) (hcodeg i hi) (hpot i hi)
      exact ⟨fx, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨fun _ => id, fun h => absurd h hi⟩
  choose fx hfx using hex
  have hUW : ∀ i < k, Disjoint (before P i) (P i) := by
    intro i hi
    refine disjoint_left.2 fun x hx hxi => ?_
    obtain ⟨i', hi', hxi'⟩ := mem_before.1 hx
    exact disjoint_left.1 (hdisjP i' (by omega) i hi (by omega)) hxi' hxi
  let M : ℕ → Finset (Sym2 V) := fun i =>
    (before P i).biUnion fun x => pairEdges (nbIn H x (P i)) (fx i x)
  have hMin : ∀ i < k, ∀ e ∈ M i, e ∈ H ∧ ∀ v ∈ e, v ∈ P i := by
    intro i hi e he
    obtain ⟨x, hx, he⟩ := mem_biUnion.1 he
    obtain ⟨a, ha, rfl⟩ := mem_image.1 he
    obtain ⟨hmap, -, hadj⟩ := (hfx i hi).1 x hx
    refine ⟨hadj a ha, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact nbIn_subset _ _ _ ha
    · exact nbIn_subset _ _ _ (hmap a ha)
  refine ⟨M, fun i hi => ⟨fun e he => (hMin i hi e he).1, fun e he => (hMin i hi e he).2⟩, ?_,
    fun i hi y T => dg_matchings_le (hfx i hi).1 y T⟩
  -- each part decomposes
  have hpart : ∀ i < k, HasTriDecomp (toPart H P i ∪ M i) := by
    intro i hi
    have h := hasTriDecomp_stars (hUW i hi) hloop (hfx i hi).1 (hfx i hi).2
    have e : (before P i).biUnion (fun x => star x (nbIn H x (P i)) ∪
        pairEdges (nbIn H x (P i)) (fx i x)) = toPart H P i ∪ M i := by
      ext f; simp only [mem_biUnion, mem_union, toPart, M]
      constructor
      · rintro ⟨x, hx, h | h⟩
        · exact Or.inl ⟨x, hx, h⟩
        · exact Or.inr ⟨x, hx, h⟩
      · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
        · exact ⟨x, hx, Or.inl h⟩
        · exact ⟨x, hx, Or.inr h⟩
    rwa [e] at h
  refine HasTriDecomp.biUnion (fun i hi => hpart i (mem_range.1 hi)) ?_
  intro i hi i' hi' hne
  simp only [Function.onFun]
  have hik := mem_range.1 (mem_coe.1 hi)
  have hik' := mem_range.1 (mem_coe.1 hi')
  -- an edge of part `i` has an endpoint in `P i`, and every endpoint in `P_{≤ i}`
  have hloc : ∀ j < k, ∀ e ∈ toPart H P j ∪ M j,
      (∃ v ∈ e, v ∈ P j) ∧ ∀ v ∈ e, ∃ j' ≤ j, v ∈ P j' := by
    intro j hj e he
    rcases mem_union.1 he with he | he
    · obtain ⟨x, hx, he⟩ := mem_biUnion.1 he
      obtain ⟨u, hu, rfl⟩ := mem_star.1 he
      obtain ⟨j', hj', hxj'⟩ := mem_before.1 hx
      refine ⟨⟨u, Sym2.mem_mk_right _ _, nbIn_subset _ _ _ hu⟩, fun v hv => ?_⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact ⟨j', hj'.le, hxj'⟩
      · exact ⟨j, le_rfl, nbIn_subset _ _ _ hu⟩
    · have := hMin j hj e he
      induction e using Sym2.ind with
      | _ a b =>
        refine ⟨⟨a, Sym2.mem_mk_left _ _, this.2 a (Sym2.mem_mk_left _ _)⟩, fun v hv => ⟨j, le_rfl,
          this.2 v hv⟩⟩
  -- an edge inside `P j` lies in `M j`; one across lies in `toPart`
  refine disjoint_left.2 fun e h1 h2 => ?_
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · -- `i < i'`: the edge has an endpoint in `P i'`, but all endpoints in `P_{≤ i}`
    obtain ⟨⟨v, hv, hvi'⟩, -⟩ := hloc i' hik' e h2
    obtain ⟨j', hj', hvj'⟩ := (hloc i hik e h1).2 v hv
    exact disjoint_left.1 (hdisjP j' (by omega) i' hik' (by omega)) hvj' hvi'
  · obtain ⟨⟨v, hv, hvi⟩, -⟩ := hloc i hik e h1
    obtain ⟨j', hj', hvj'⟩ := (hloc i' hik' e h2).2 v hv
    exact disjoint_left.1 (hdisjP j' (by omega) i hik (by omega)) hvj' hvi

end BKLOT
