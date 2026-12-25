/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.AbsTri

/-!
# Images of triangle decompositions

A map that is injective on the vertices of an edge set carries a triangle decomposition of the
edge set to one of its image. This transports the abstract absorbers on `ℕ` to the host graph.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

theorem triEdges_image {t : Finset α} {f : α → β} (hf : Set.InjOn f t) :
    triEdges (t.image f) = (triEdges t).image (Sym2.map f) := by
  ext e
  rw [mem_triEdges]
  constructor
  · rintro ⟨hv, hd⟩
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨a, ha, rfl⟩ := mem_image.1 (hv x (Sym2.mem_mk_left _ _))
      obtain ⟨b, hb, rfl⟩ := mem_image.1 (hv _ (Sym2.mem_mk_right _ _))
      refine mem_image.2 ⟨s(a, b), mem_triEdges.2 ⟨fun v hv => ?_, fun h => hd ?_⟩, by simp⟩
      · rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
      · rw [Sym2.mk_isDiag_iff] at h ⊢
        rw [h]
  · intro he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    obtain ⟨hv, hd⟩ := mem_triEdges.1 he'
    induction e' using Sym2.ind with
    | _ a b =>
      have ha := hv a (Sym2.mem_mk_left _ _)
      have hb := hv b (Sym2.mem_mk_right _ _)
      rw [Sym2.map_mk]
      refine ⟨fun v hv => ?_, fun h => hd ?_⟩
      · rcases Sym2.mem_iff.1 hv with rfl | rfl
        · exact mem_image_of_mem f ha
        · exact mem_image_of_mem f hb
      · rw [Sym2.mk_isDiag_iff] at h ⊢
        exact hf ha hb h

theorem map_eq_of_injOn {E : Finset (Sym2 α)} {f : α → β}
    (hf : Set.InjOn f {x | ∃ e ∈ E, x ∈ e}) {a b : Sym2 α} (ha : a ∈ E) (hb : b ∈ E)
    (h : Sym2.map f a = Sym2.map f b) : a = b := by
  induction a using Sym2.ind with
  | _ x y =>
    induction b using Sym2.ind with
    | _ z w =>
      have hx : ∃ e ∈ E, x ∈ e := ⟨_, ha, Sym2.mem_mk_left _ _⟩
      have hy : ∃ e ∈ E, y ∈ e := ⟨_, ha, Sym2.mem_mk_right _ _⟩
      have hz : ∃ e ∈ E, z ∈ e := ⟨_, hb, Sym2.mem_mk_left _ _⟩
      have hw : ∃ e ∈ E, w ∈ e := ⟨_, hb, Sym2.mem_mk_right _ _⟩
      rw [Sym2.map_mk, Sym2.map_mk, Sym2.eq_iff] at h
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [hf hx hz h1, hf hy hw h2]
      · rw [hf hx hw h1, hf hy hz h2, Sym2.eq_swap]

/-- **A map injective on the vertices carries a triangle decomposition to the image.** -/
theorem HasTriDecomp.image {E : Finset (Sym2 α)} (h : HasTriDecomp E) {f : α → β}
    (hf : Set.InjOn f {x | ∃ e ∈ E, x ∈ e}) : HasTriDecomp (E.image (Sym2.map f)) := by
  obtain ⟨D, hc, hd, hu⟩ := h
  have hsub : ∀ t ∈ D, triEdges t ⊆ E := fun t ht => hu ▸ subset_biUnion_of_mem _ ht
  have hvert : ∀ t ∈ D, ∀ x ∈ t, ∃ e ∈ E, x ∈ e := by
    intro t ht x hx
    obtain ⟨y, hy, hxy⟩ : ∃ y ∈ t, y ≠ x := by
      by_contra hc'
      push_neg at hc'
      have h1 := card_le_card (show t ⊆ {x} from fun y hy => mem_singleton.2 (hc' y hy))
      rw [hc t ht, card_singleton] at h1
      omega
    refine ⟨s(x, y), hsub t ht (mem_triEdges.2 ⟨fun v hv => ?_, fun h' => ?_⟩),
      Sym2.mem_mk_left _ _⟩
    · rcases Sym2.mem_iff.1 hv with rfl | rfl <;> assumption
    · exact hxy (Sym2.mk_isDiag_iff.1 h').symm
  have hinj : ∀ t ∈ D, Set.InjOn f t := fun t ht x hx y hy hxy =>
    hf (hvert t ht x hx) (hvert t ht y hy) hxy
  refine ⟨D.image (Finset.image f), ?_, ?_, ?_⟩
  · intro t' ht'
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ht'
    rw [card_image_of_injOn (hinj t ht), hc t ht]
  · intro t₁' h₁ t₂' h₂ hne
    obtain ⟨t₁, ht₁, rfl⟩ := mem_image.1 (mem_coe.1 h₁)
    obtain ⟨t₂, ht₂, rfl⟩ := mem_image.1 (mem_coe.1 h₂)
    have hne' : t₁ ≠ t₂ := fun h' => hne (by rw [h'])
    change Disjoint (triEdges (t₁.image f)) (triEdges (t₂.image f))
    rw [triEdges_image (hinj t₁ ht₁), triEdges_image (hinj t₂ ht₂)]
    refine disjoint_left.2 fun e he₁ he₂ => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 he₁
    obtain ⟨b, hb, hab⟩ := mem_image.1 he₂
    have hba : b = a := map_eq_of_injOn hf (hsub _ ht₂ hb) (hsub _ ht₁ ha) hab
    exact disjoint_left.1 (hd (mem_coe.2 ht₁) (mem_coe.2 ht₂) hne') ha (hba ▸ hb)
  · rw [image_biUnion, ← hu, biUnion_image]
    exact biUnion_congr rfl fun t ht => triEdges_image (hinj t ht)

end BKLOT
