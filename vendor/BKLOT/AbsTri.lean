/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.EmbeddingMany

/-!
# Triangle decompositions of edge sets

The absorbers of Section 6 are built abstractly, as edge sets on `ℕ`, and then embedded into the
host graph (`BKLOT.exists_many_embeddings`). An edge set `E` has a triangle decomposition when it
is the edge-disjoint union of the edge sets of three-element vertex sets.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {α : Type*} [DecidableEq α]

/-- The three edges of a triangle `t` (in general, the non-loop pairs of `t`). -/
def triEdges (t : Finset α) : Finset (Sym2 α) := t.sym2.filter fun e => ¬ e.IsDiag

theorem mem_triEdges {t : Finset α} {e : Sym2 α} :
    e ∈ triEdges t ↔ (∀ v ∈ e, v ∈ t) ∧ ¬ e.IsDiag := by
  simp [triEdges, Finset.mem_sym2_iff]

/-- `D` is a triangle decomposition of `E`. -/
def IsTriDecomp (E : Finset (Sym2 α)) (D : Finset (Finset α)) : Prop :=
  (∀ t ∈ D, t.card = 3) ∧ (D : Set (Finset α)).PairwiseDisjoint triEdges ∧
    D.biUnion triEdges = E

/-- `E` has a triangle decomposition. -/
def HasTriDecomp (E : Finset (Sym2 α)) : Prop := ∃ D, IsTriDecomp E D

theorem hasTriDecomp_empty : HasTriDecomp (∅ : Finset (Sym2 α)) :=
  ⟨∅, by simp, by simp, by simp⟩

theorem card_triEdges {t : Finset α} (ht : t.card = 3) : (triEdges t).card = 3 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 ht
  have : triEdges {a, b, c} = {s(a, b), s(a, c), s(b, c)} := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_triEdges, Sym2.mem_iff, forall_eq_or_imp, forall_eq, mem_insert,
        mem_singleton, Sym2.mk_isDiag_iff, Sym2.eq_iff]
      constructor
      · rintro ⟨⟨hx, hy⟩, hxy⟩
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
          simp_all [eq_comm]
  rw [this, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp [Sym2.eq_iff, hab, hac, hbc, hab.symm, hbc.symm]
  · simp [Sym2.eq_iff, hab, hac, hbc, hab.symm, hac.symm]

/-- A triangle has a triangle decomposition. -/
theorem hasTriDecomp_triangle {t : Finset α} (ht : t.card = 3) : HasTriDecomp (triEdges t) :=
  ⟨{t}, by simpa using ht, by simp, by simp⟩

/-- The disjoint union of two edge sets with triangle decompositions has one. -/
theorem HasTriDecomp.union {E₁ E₂ : Finset (Sym2 α)} (h₁ : HasTriDecomp E₁)
    (h₂ : HasTriDecomp E₂) (hd : Disjoint E₁ E₂) : HasTriDecomp (E₁ ∪ E₂) := by
  classical
  obtain ⟨D₁, h1c, h1d, h1u⟩ := h₁
  obtain ⟨D₂, h2c, h2d, h2u⟩ := h₂
  have hsub₁ : ∀ t ∈ D₁, triEdges t ⊆ E₁ := fun t ht => h1u ▸ subset_biUnion_of_mem _ ht
  have hsub₂ : ∀ t ∈ D₂, triEdges t ⊆ E₂ := fun t ht => h2u ▸ subset_biUnion_of_mem _ ht
  refine ⟨D₁ ∪ D₂, fun t ht => ?_, ?_, by rw [union_biUnion, h1u, h2u]⟩
  · rcases mem_union.1 ht with h | h
    · exact h1c t h
    · exact h2c t h
  · intro s hs t ht hst
    simp only [coe_union, Set.mem_union, mem_coe] at hs ht
    rcases hs with hs | hs <;> rcases ht with ht | ht
    · exact h1d hs ht hst
    · exact hd.mono (hsub₁ s hs) (hsub₂ t ht)
    · exact (hd.mono (hsub₁ t ht) (hsub₂ s hs)).symm
    · exact h2d hs ht hst

/-- A finite disjoint union of edge sets with triangle decompositions has one. -/
theorem HasTriDecomp.biUnion {ι : Type*} [DecidableEq ι] {s : Finset ι}
    {E : ι → Finset (Sym2 α)} (h : ∀ i ∈ s, HasTriDecomp (E i))
    (hd : (s : Set ι).PairwiseDisjoint E) : HasTriDecomp (s.biUnion E) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasTriDecomp_empty (α := α)
  | insert a s ha ih =>
    rw [biUnion_insert]
    refine HasTriDecomp.union (h a (mem_insert_self _ _))
      (ih (fun i hi => h i (mem_insert_of_mem hi)) (hd.subset (by simp))) ?_
    rw [disjoint_biUnion_right]
    intro i hi
    exact hd (by simp) (by simp [hi]) (fun h' => ha (h' ▸ hi))

end BKLOT
