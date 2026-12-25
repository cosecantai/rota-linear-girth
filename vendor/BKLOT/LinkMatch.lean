/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card

/-!
# Hall's theorem with deficiency

If, for all `S ⊆ X` and `T ⊆ Y` with `|S| + |T| > |Y| + d`, some `x ∈ S` is related to some
`y ∈ T`, then the relation has a matching covering all but at most `d` vertices of `X`. (Add `d`
vertices to `Y` related to everything and apply Hall's theorem.)
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [DecidableEq W]

/-- **Hall's theorem with deficiency.** -/
theorem exists_matching_deficiency {X Y : Finset W} (R : W → W → Prop) [DecidableRel R] (d : ℕ)
    (h : ∀ S ⊆ X, ∀ T ⊆ Y, #Y + d < #S + #T → ∃ x ∈ S, ∃ y ∈ T, R x y) :
    ∃ X' ⊆ X, #X ≤ #X' + d ∧ ∃ f : W → W, (∀ x ∈ X', f x ∈ Y ∧ R x (f x)) ∧ Set.InjOn f X' := by
  classical
  let t : {x // x ∈ X} → Finset (W ⊕ Fin d) := fun x =>
    (Y.filter fun y => R x.1 y).map Function.Embedding.inl ∪ univ.map Function.Embedding.inr
  have hHall : ∀ s : Finset {x // x ∈ X}, #s ≤ #(s.biUnion t) := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · simp
    set S := s.map (Function.Embedding.subtype _) with hS
    set NS := Y.filter fun y => ∃ x ∈ S, R x y with hNS
    have h1 : #s ≤ #NS + d := by
      by_contra hcon
      push Not at hcon
      have hSX : S ⊆ X := by
        intro x hx
        obtain ⟨x', -, rfl⟩ := mem_map.1 hx
        exact x'.2
      have hNSY : NS ⊆ Y := filter_subset _ _
      have hc1 : #(Y \ NS) = #Y - #NS := card_sdiff_of_subset hNSY
      have hc2 : #NS ≤ #Y := card_le_card hNSY
      have hc3 : #S = #s := card_map _
      obtain ⟨x, hx, y, hy, hxy⟩ := h S hSX (Y \ NS) sdiff_subset (by omega)
      exact (mem_sdiff.1 hy).2 (mem_filter.2 ⟨(mem_sdiff.1 hy).1, x, hx, hxy⟩)
    have h2 : NS.map Function.Embedding.inl ∪
        (univ : Finset (Fin d)).map (Function.Embedding.inr : Fin d ↪ W ⊕ Fin d) ⊆
        s.biUnion t := by
      intro z hz
      rcases mem_union.1 hz with hz | hz
      · obtain ⟨y, hy, rfl⟩ := mem_map.1 hz
        obtain ⟨hyY, x, hx, hxy⟩ := mem_filter.1 hy
        obtain ⟨x', hx', rfl⟩ := mem_map.1 hx
        exact mem_biUnion.2 ⟨x', hx', mem_union_left _ (mem_map.2 ⟨y, mem_filter.2 ⟨hyY, hxy⟩, rfl⟩)⟩
      · exact mem_biUnion.2 ⟨x₀, hx₀, mem_union_right _ hz⟩
    have h3 : #(NS.map Function.Embedding.inl ∪
        (univ : Finset (Fin d)).map (Function.Embedding.inr : Fin d ↪ W ⊕ Fin d)) = #NS + d := by
      rw [card_union_of_disjoint, card_map, card_map, card_univ, Fintype.card_fin]
      refine disjoint_left.2 fun z hz hz' => ?_
      obtain ⟨y, -, rfl⟩ := mem_map.1 hz
      obtain ⟨i, -, hi⟩ := mem_map.1 hz'
      cases hi
    exact h1.trans (h3 ▸ card_le_card h2)
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hHall
  set X' := (X.attach.filter fun x => (f x).isLeft).map (Function.Embedding.subtype _) with hX'
  set g : W → W := fun x => if hx : x ∈ X then Sum.elim id (fun _ => x) (f ⟨x, hx⟩) else x
    with hg
  have hleft : ∀ x (hx : x ∈ X), (f ⟨x, hx⟩).isLeft →
      f ⟨x, hx⟩ = Sum.inl (g x) ∧ g x ∈ Y ∧ R x (g x) := by
    intro x hx hl
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 hl
    have hyt := hft ⟨x, hx⟩
    rw [hy] at hyt
    rcases mem_union.1 hyt with hyt | hyt
    · obtain ⟨y', hy', hyy⟩ := mem_map.1 hyt
      have hyy' : y' = y := Sum.inl_injective hyy
      rw [hyy'] at hy'
      have hgx : g x = y := by simp [hg, hx, hy]
      rw [hgx]
      exact ⟨hy, (mem_filter.1 hy').1, (mem_filter.1 hy').2⟩
    · obtain ⟨i, -, hi⟩ := mem_map.1 hyt
      cases hi
  refine ⟨X', fun x hx => ?_, ?_, g, fun x hx => ?_, fun x hx x' hx' hxx' => ?_⟩
  · obtain ⟨x', -, rfl⟩ := mem_map.1 hx; exact x'.2
  · -- the unmatched vertices are injected into the `d` new vertices
    have hsplit := card_filter_add_card_filter_not (s := X.attach) (p := fun x => (f x).isLeft)
    rw [card_attach] at hsplit
    have hright : #(X.attach.filter fun x => ¬ (f x).isLeft) ≤ d := by
      calc #(X.attach.filter fun x => ¬ (f x).isLeft)
          = #((X.attach.filter fun x => ¬ (f x).isLeft).image f) :=
            (card_image_of_injective _ hfinj).symm
        _ ≤ #(univ.map (Function.Embedding.inr : Fin d ↪ W ⊕ Fin d)) := by
            refine card_le_card fun z hz => ?_
            obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
            have hnl := (mem_filter.1 hx).2
            rcases hfx : f x with y | i
            · rw [hfx] at hnl; simp at hnl
            · exact mem_map.2 ⟨i, mem_univ _, rfl⟩
        _ = d := by rw [card_map, card_univ, Fintype.card_fin]
    rw [hX', card_map]
    omega
  · obtain ⟨x', hx'', rfl⟩ := mem_map.1 hx
    have := hleft x'.1 x'.2 (by simpa using (mem_filter.1 hx'').2)
    exact ⟨this.2.1, this.2.2⟩
  · obtain ⟨y, hy, rfl⟩ := mem_map.1 (mem_coe.1 hx)
    obtain ⟨y', hy', rfl⟩ := mem_map.1 (mem_coe.1 hx')
    have h1 := hleft y.1 y.2 (by simpa using (mem_filter.1 hy).2)
    have h2 := hleft y'.1 y'.2 (by simpa using (mem_filter.1 hy').2)
    have : f y = f y' := by
      have e1 : f ⟨y.1, y.2⟩ = f y := rfl
      have e2 : f ⟨y'.1, y'.2⟩ = f y' := rfl
      rw [← e1, ← e2, h1.1, h2.1]
      simp only [Function.Embedding.subtype_apply] at hxx'
      rw [hxx']
    exact congrArg Subtype.val (hfinj this)

end BKLOT
