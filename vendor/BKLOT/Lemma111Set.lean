/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma111Aux

/-!
# The graphs of the proof of Lemma 11.1

With `X = G[P]` the crossing edges of `E`, a reserve `R ⊆ X`, a balancing graph
`B ⊆ E - G₀ - R`, `G₃ = X - R - B`, `G₄ ⊆ G₃` (the leftover of the approximate decomposition),
`B' ⊆ B` (the part of `B` used for balancing), `G₅ = E - (G₃ - G₄) - B` and
`G₆ = (G₅ ∪ B') - G₀`, we describe the edges of `G₆` and show that the three decompositions
`G₃ - G₄`, `B - B'` and `G₆[P] ∪ ⋃ M_i` combine into a decomposition of `X ∪ H`, where `H` consists of
the edges of `B - B'` inside the parts and the matchings `M_i`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {V : Type*} [Fintype V] [DecidableEq V]

section Graphs

variable (P : ℕ → Finset V) (k : ℕ) (E G0 R B B' G4 : Finset (Sym2 V))

/-- `G₃ = G[P] - R - B`. -/
def g3 : Finset (Sym2 V) := (crossK P k E \ R) \ B

/-- `G₅ = G - (G₃ - G₄) - B`. -/
def g5 : Finset (Sym2 V) := (E \ (g3 P k E R B \ G4)) \ B

/-- `G₆ = (G₅ ∪ B') - G₀`. -/
def g6 : Finset (Sym2 V) := (g5 P k E R B G4 ∪ B') \ G0

variable {P k E G0 R B B' G4}

theorem g3_subset : g3 P k E R B ⊆ E := fun _ h =>
  crossK_subset _ _ _ (mem_sdiff.1 (mem_sdiff.1 h).1).1

theorem g5_subset : g5 P k E R B G4 ⊆ E := fun _ h => (mem_sdiff.1 (mem_sdiff.1 h).1).1

theorem g6_subset (hB' : B' ⊆ B) (hB : B ⊆ E) : g6 P k E G0 R B B' G4 ⊆ E := by
  intro e he
  rcases mem_union.1 (mem_sdiff.1 he).1 with h | h
  · exact g5_subset h
  · exact hB (hB' h)

theorem g6_subset_sdiff (hB' : B' ⊆ B) (hB : B ⊆ E) : g6 P k E G0 R B B' G4 ⊆ E \ G0 :=
  fun _ he => mem_sdiff.2 ⟨g6_subset hB' hB he, (mem_sdiff.1 he).2⟩

/-- The crossing edges of `G₆`. -/
theorem mem_g6_cross (hRX : R ⊆ crossK P k E) (hG0 : G0 ⊆ E \ crossK P k E)
    (hBR : Disjoint B R) (hBE : B ⊆ E) (hB' : B' ⊆ B) (hG4 : G4 ⊆ g3 P k E R B) {e : Sym2 V}
    (he : e ∈ crossK P k E ∨ e ∉ E) :
    e ∈ g6 P k E G0 R B B' G4 ↔ e ∈ R ∨ e ∈ G4 ∨ e ∈ B' := by
  have hG0X : ∀ e ∈ G0, e ∉ crossK P k E := fun e h => (mem_sdiff.1 (hG0 h)).2
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_sdiff.1 h
    rcases mem_union.1 h1 with h1 | h1
    · obtain ⟨h3, h4⟩ := mem_sdiff.1 h1
      obtain ⟨h5, h6⟩ := mem_sdiff.1 h3
      rcases he with he | he
      · by_cases hR : e ∈ R
        · exact Or.inl hR
        · have : e ∈ g3 P k E R B := mem_sdiff.2 ⟨mem_sdiff.2 ⟨he, hR⟩, h4⟩
          by_cases h7 : e ∈ G4
          · exact Or.inr (Or.inl h7)
          · exact absurd (mem_sdiff.2 ⟨this, h7⟩) h6
      · exact absurd h5 he
    · exact Or.inr (Or.inr h1)
  · rintro (h | h | h)
    · have hX := hRX h
      refine mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨crossK_subset _ _ _ hX,
        fun h' => ?_⟩, fun h' => disjoint_left.1 hBR h' h⟩), fun h' => hG0X e h' hX⟩
      exact (mem_sdiff.1 (mem_sdiff.1 (mem_sdiff.1 h').1).1).2 h
    · have h3 := hG4 h
      have hX : e ∈ crossK P k E := (mem_sdiff.1 (mem_sdiff.1 h3).1).1
      exact mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨crossK_subset _ _ _ hX,
        fun h' => (mem_sdiff.1 h').2 h⟩, (mem_sdiff.1 h3).2⟩), fun h' => hG0X e h' hX⟩
    · refine mem_sdiff.2 ⟨mem_union_right _ h, fun h' => ?_⟩
      rcases he with he | he
      · exact hG0X e h' he
      · exact he (hBE (hB' h))

/-- The edges of `G₆` inside the parts. -/
theorem mem_g6_inside {e : Sym2 V} (he : e ∉ crossK P k E) :
    e ∈ g6 P k E G0 R B B' G4 ↔ e ∉ G0 ∧ ((e ∈ E ∧ e ∉ B) ∨ e ∈ B') := by
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := mem_sdiff.1 h
    refine ⟨h2, ?_⟩
    rcases mem_union.1 h1 with h1 | h1
    · exact Or.inl ⟨(mem_sdiff.1 (mem_sdiff.1 h1).1).1, (mem_sdiff.1 h1).2⟩
    · exact Or.inr h1
  · rintro ⟨h2, ⟨h3, h4⟩ | h3⟩
    · refine mem_sdiff.2 ⟨mem_union_left _ (mem_sdiff.2 ⟨mem_sdiff.2 ⟨h3, fun h' => he ?_⟩, h4⟩), h2⟩
      exact (mem_sdiff.1 (mem_sdiff.1 (mem_sdiff.1 h').1).1).1
    · exact mem_sdiff.2 ⟨mem_union_right _ h3, h2⟩

/-- The crossing edges of `G₅`. -/
theorem mem_g5_cross (hRX : R ⊆ crossK P k E) (hBR : Disjoint B R) (hG4 : G4 ⊆ g3 P k E R B)
    {e : Sym2 V} (he : e ∈ crossK P k E ∨ e ∉ E) :
    e ∈ g5 P k E R B G4 ↔ e ∈ R ∨ e ∈ G4 := by
  constructor
  · intro h
    obtain ⟨h1, h4⟩ := mem_sdiff.1 h
    obtain ⟨h5, h6⟩ := mem_sdiff.1 h1
    rcases he with he | he
    · by_cases hR : e ∈ R
      · exact Or.inl hR
      · have : e ∈ g3 P k E R B := mem_sdiff.2 ⟨mem_sdiff.2 ⟨he, hR⟩, h4⟩
        by_cases h7 : e ∈ G4
        · exact Or.inr h7
        · exact absurd (mem_sdiff.2 ⟨this, h7⟩) h6
    · exact absurd h5 he
  · rintro (h | h)
    · have hX := hRX h
      refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨crossK_subset _ _ _ hX, fun h' => ?_⟩,
        fun h' => disjoint_left.1 hBR h' h⟩
      exact (mem_sdiff.1 (mem_sdiff.1 (mem_sdiff.1 h').1).1).2 h
    · have h3 := hG4 h
      have hX : e ∈ crossK P k E := (mem_sdiff.1 (mem_sdiff.1 h3).1).1
      exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨crossK_subset _ _ _ hX, fun h' => (mem_sdiff.1 h').2 h⟩,
        (mem_sdiff.1 h3).2⟩

/-- The edges of `G₅` inside the parts. -/
theorem mem_g5_inside {e : Sym2 V} (he : e ∉ crossK P k E) :
    e ∈ g5 P k E R B G4 ↔ e ∈ E ∧ e ∉ B := by
  constructor
  · intro h
    exact ⟨(mem_sdiff.1 (mem_sdiff.1 h).1).1, (mem_sdiff.1 h).2⟩
  · rintro ⟨h3, h4⟩
    refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨h3, fun h' => he ?_⟩, h4⟩
    exact (mem_sdiff.1 (mem_sdiff.1 (mem_sdiff.1 h').1).1).1

/-- **The final decomposition of Lemma 11.1.** -/
theorem assemble111 (hRX : R ⊆ crossK P k E) (hG0 : G0 ⊆ E \ crossK P k E)
    (hBR : Disjoint B R) (hBE : B ⊆ E) (hBG0 : Disjoint B G0) (hB' : B' ⊆ B)
    (hG4 : G4 ⊆ g3 P k E R B) (hcov : ∀ v, ∃ i < k, v ∈ P i)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hF1 : HasTriDecomp (g3 P k E R B \ G4)) (hF2 : HasTriDecomp (B \ B'))
    {M : ℕ → Finset (Sym2 V)} (hM : ∀ i < k, M i ⊆ g6 P k E G0 R B B' G4 ∧ ∀ e ∈ M i, ∀ v ∈ e, v ∈ P i)
    (hF3 : HasTriDecomp ((range k).biUnion fun i => toPart (g6 P k E G0 R B B' G4) P i ∪ M i)) :
    ((B \ B') \ crossK P k E ∪ (range k).biUnion M) ⊆ (E \ G0) \ crossK P k E ∧
      HasTriDecomp (crossK P k E ∪ ((B \ B') \ crossK P k E ∪ (range k).biUnion M)) := by
  set X := crossK P k E with hX
  set G6 := g6 P k E G0 R B B' G4 with hG6
  have hMX : ∀ i < k, ∀ e ∈ M i, e ∉ X := by
    intro i hi e he hx
    refine (mem_filter.1 hx).2 i hi fun v hv => (hM i hi).2 e he v hv
  have hMG6 : ∀ i < k, M i ⊆ G6 := fun i hi => (hM i hi).1
  have hG6E : G6 ⊆ E \ G0 := g6_subset_sdiff hB' hBE
  refine ⟨union_subset (fun e he => ?_) (biUnion_subset.2 fun i hi e he => ?_), ?_⟩
  · obtain ⟨he1, he2⟩ := mem_sdiff.1 he
    have heB := (mem_sdiff.1 he1).1
    exact mem_sdiff.2 ⟨mem_sdiff.2 ⟨hBE heB, fun h => disjoint_left.1 hBG0 heB h⟩, he2⟩
  · have hi := mem_range.1 hi
    exact mem_sdiff.2 ⟨hG6E (hMG6 i hi he), hMX i hi e he⟩
  -- the three decompositions
  have hF3' : (range k).biUnion (fun i => toPart G6 P i ∪ M i) = crossK P k G6 ∪ (range k).biUnion M := by
    rw [biUnion_union, biUnion_toPart hdisjP hcov]
  rw [hF3'] at hF3
  have hset : X ∪ ((B \ B') \ X ∪ (range k).biUnion M) =
      (g3 P k E R B \ G4 ∪ (B \ B')) ∪ (crossK P k G6 ∪ (range k).biUnion M) := by
    ext e
    simp only [mem_union]
    constructor
    · rintro (hx | (hb | hm))
      · by_cases h3 : e ∈ g3 P k E R B
        · by_cases h4 : e ∈ G4
          · refine Or.inr (Or.inl (mem_filter.2 ⟨(mem_g6_cross hRX hG0 hBR hBE hB' hG4
              (Or.inl hx)).2 (Or.inr (Or.inl h4)), (mem_filter.1 hx).2⟩))
          · exact Or.inl (Or.inl (mem_sdiff.2 ⟨h3, h4⟩))
        · by_cases hb : e ∈ B
          · by_cases hb' : e ∈ B'
            · exact Or.inr (Or.inl (mem_filter.2 ⟨(mem_g6_cross hRX hG0 hBR hBE hB' hG4
                (Or.inl hx)).2 (Or.inr (Or.inr hb')), (mem_filter.1 hx).2⟩))
            · exact Or.inl (Or.inr (mem_sdiff.2 ⟨hb, hb'⟩))
          · have hR : e ∈ R := by
              by_contra hR
              exact h3 (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx, hR⟩, hb⟩)
            exact Or.inr (Or.inl (mem_filter.2 ⟨(mem_g6_cross hRX hG0 hBR hBE hB' hG4
              (Or.inl hx)).2 (Or.inl hR), (mem_filter.1 hx).2⟩))
      · exact Or.inl (Or.inr (mem_sdiff.1 hb).1)
      · exact Or.inr (Or.inr hm)
    · rintro ((h3 | hb) | (hc | hm))
      · exact Or.inl ((mem_sdiff.1 (mem_sdiff.1 (mem_sdiff.1 h3).1).1).1)
      · by_cases hx : e ∈ X
        · exact Or.inl hx
        · exact Or.inr (Or.inl (mem_sdiff.2 ⟨hb, hx⟩))
      · have hc' := mem_filter.1 hc
        exact Or.inl (mem_filter.2 ⟨g6_subset hB' hBE hc'.1, hc'.2⟩)
      · exact Or.inr (Or.inr hm)
  rw [hset]
  have hG3B : Disjoint (g3 P k E R B) B := disjoint_left.2 fun e h1 h2 => (mem_sdiff.1 h1).2 h2
  have hd12 : Disjoint (g3 P k E R B \ G4) (B \ B') :=
    disjoint_left.2 fun e h1 h2 => disjoint_left.1 hG3B (mem_sdiff.1 h1).1 (mem_sdiff.1 h2).1
  have hF3G6 : crossK P k G6 ∪ (range k).biUnion M ⊆ G6 :=
    union_subset (crossK_subset _ _ _) (biUnion_subset.2 fun i hi => hMG6 i (mem_range.1 hi))
  have hd3 : Disjoint (g3 P k E R B \ G4 ∪ (B \ B')) G6 := by
    refine disjoint_left.2 fun e h1 h2 => ?_
    obtain ⟨h2a, -⟩ := mem_sdiff.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · rcases mem_union.1 h2a with h2a | h2a
      · exact (mem_sdiff.1 (mem_sdiff.1 h2a).1).2 h1
      · exact disjoint_left.1 hG3B (mem_sdiff.1 h1).1 (hB' h2a)
    · rcases mem_union.1 h2a with h2a | h2a
      · exact (mem_sdiff.1 h2a).2 (mem_sdiff.1 h1).1
      · exact (mem_sdiff.1 h1).2 h2a
  exact (hF1.union hF2 hd12).union hF3 (disjoint_of_subset_right hF3G6 hd3)

end Graphs

end BKLOT
