/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Cor94b
public import BKLOT.Lemma81

/-!
# Auxiliary facts for Lemma 11.1

* a tripartite edge set with a triangle decomposition is balanced at every vertex;
* degrees split along disjoint unions and differences;
* the edges at a vertex of a part `P i` into a cell of another part are crossing edges.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem dg_union_of_disjoint {X Y : Finset (Sym2 V)} (h : Disjoint X Y) (v : V) (T : Finset V) :
    dg (X ∪ Y) v T = dg X v T + dg Y v T := by
  unfold dg
  rw [← card_union_of_disjoint]
  · congr 1
    ext z
    simp only [mem_nbIn, mem_union]
    tauto
  · refine disjoint_left.2 fun z h1 h2 => disjoint_left.1 h (mem_nbIn.1 h1).2 (mem_nbIn.1 h2).2

theorem dg_mono {X Y : Finset (Sym2 V)} (h : X ⊆ Y) (v : V) (T : Finset V) : dg X v T ≤ dg Y v T :=
  card_le_card fun z hz => mem_nbIn.2 ⟨(mem_nbIn.1 hz).1, h (mem_nbIn.1 hz).2⟩

theorem dg_mono_right (X : Finset (Sym2 V)) (v : V) {T T' : Finset V} (h : T ⊆ T') :
    dg X v T ≤ dg X v T' :=
  card_le_card fun z hz => mem_nbIn.2 ⟨h (mem_nbIn.1 hz).1, (mem_nbIn.1 hz).2⟩

theorem dg_le_card (X : Finset (Sym2 V)) (v : V) (T : Finset V) : dg X v T ≤ #T :=
  card_le_card (filter_subset _ _)

theorem dg_sdiff_le (X Y : Finset (Sym2 V)) (v : V) (T : Finset V) :
    dg X v T ≤ dg (X \ Y) v T + dg Y v T := by
  unfold dg
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  obtain ⟨hzT, he⟩ := mem_nbIn.1 hz
  by_cases hY : s(v, z) ∈ Y
  · exact mem_union_right _ (mem_nbIn.2 ⟨hzT, hY⟩)
  · exact mem_union_left _ (mem_nbIn.2 ⟨hzT, mem_sdiff.2 ⟨he, hY⟩⟩)

theorem dg_eq_of_agree {X Y : Finset (Sym2 V)} {v : V} {T : Finset V}
    (h : ∀ z ∈ T, s(v, z) ∈ X ↔ s(v, z) ∈ Y) : dg X v T = dg Y v T := by
  unfold dg nbIn
  congr 1
  exact filter_congr fun z hz => h z hz

theorem dg_le_edeg' (X : Finset (Sym2 V)) (v : V) (T : Finset V) : dg X v T ≤ edeg X v :=
  (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (mem_nbIn.1 hy).2⟩).trans
    (card_nbrs_le_edeg X v)

/-- The edges at `v` of a triangle `t ∋ v` with vertices in three classes. -/
theorem dg_triEdges_cls (part : V → Fin 3) {t : Finset V} (ht : #t = 3)
    (h3 : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → part x ≠ part y) {v : V} (hv : v ∈ t) {j : Fin 3}
    (hj : j ≠ part v) : dg (triEdges t) v (cls part univ j) = 1 := by
  have hinj : Set.InjOn part t := fun x hx y hy hxy => by
    by_contra h
    exact h3 x hx y hy h hxy
  have himg : t.image part = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn hinj, ht, Fintype.card_fin]
  have hjm : j ∈ t.image part := by rw [himg]; exact mem_univ j
  obtain ⟨w, hw, hwj⟩ := mem_image.1 hjm
  unfold dg
  rw [card_eq_one]
  refine ⟨w, ?_⟩
  ext z
  simp only [mem_nbIn, cls, mem_filter, mem_univ, true_and, mem_triEdges, Sym2.mem_iff,
    forall_eq_or_imp, forall_eq, Sym2.mk_isDiag_iff, mem_singleton]
  constructor
  · rintro ⟨hz, ⟨-, hzt⟩, -⟩
    exact hinj hzt hw (hz.trans hwj.symm)
  · rintro rfl
    exact ⟨hwj, ⟨hv, hw⟩, fun h => hj (by rw [h, hwj])⟩

theorem dg_triEdges_of_not_mem {t : Finset V} {v : V} (hv : v ∉ t) (T : Finset V) :
    dg (triEdges t) v T = 0 := by
  unfold dg nbIn
  rw [card_eq_zero, filter_eq_empty_iff]
  intro w _ h
  exact hv ((mem_triEdges.1 h).1 v (Sym2.mem_mk_left _ _))

/-- **A tripartite edge set with a triangle decomposition is balanced.** -/
theorem dg_cls_univ_of_hasTriDecomp (part : V → Fin 3) {X : Finset (Sym2 V)} (h : HasTriDecomp X)
    (hX3 : ∀ x y, s(x, y) ∈ X → part x ≠ part y) (v : V) {j j' : Fin 3} (hj : j ≠ part v)
    (hj' : j' ≠ part v) : dg X v (cls part univ j) = dg X v (cls part univ j') := by
  obtain ⟨D, hD3, hDd, rfl⟩ := h
  have hsum : ∀ T : Finset V, dg (D.biUnion triEdges) v T = ∑ t ∈ D, dg (triEdges t) v T := by
    intro T
    unfold dg
    have : nbIn (D.biUnion triEdges) v T = D.biUnion fun t => nbIn (triEdges t) v T := by
      ext z; simp only [mem_nbIn, mem_biUnion]; tauto
    rw [this, card_biUnion]
    intro s hs t ht hst
    refine disjoint_left.2 fun z h1 h2 => ?_
    exact disjoint_left.1 (hDd hs ht hst) (mem_nbIn.1 h1).2 (mem_nbIn.1 h2).2
  have h3 : ∀ t ∈ D, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → part x ≠ part y := fun t ht x hx y hy hxy =>
    hX3 x y (mem_biUnion.2 ⟨t, ht, mem_triEdges.2 ⟨fun w hw => by
      rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption, by simpa using hxy⟩⟩)
  rw [hsum, hsum]
  refine sum_congr rfl fun t ht => ?_
  by_cases hv : v ∈ t
  · rw [dg_triEdges_cls part (hD3 t ht) (h3 t ht) hv hj,
      dg_triEdges_cls part (hD3 t ht) (h3 t ht) hv hj']
  · rw [dg_triEdges_of_not_mem hv, dg_triEdges_of_not_mem hv]

section Cells

variable {P : ℕ → Finset V} {k : ℕ}

theorem cls_univ_eq_biUnion (part : V → Fin 3) (hcov : ∀ v, ∃ i < k, v ∈ P i) (j : Fin 3) :
    cls part univ j = (range k).biUnion fun i => cls part (P i) j := by
  ext v
  simp only [cls, mem_filter, mem_univ, true_and, mem_biUnion, mem_range]
  constructor
  · intro hv
    obtain ⟨i, hi, hvi⟩ := hcov v
    exact ⟨i, hi, hvi, hv⟩
  · rintro ⟨i, -, -, hv⟩; exact hv

theorem dg_cls_univ_sum (part : V → Fin 3) (hcov : ∀ v, ∃ i < k, v ∈ P i)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) (X : Finset (Sym2 V)) (v : V)
    (j : Fin 3) : dg X v (cls part univ j) = ∑ i ∈ range k, dg X v (cls part (P i) j) := by
  rw [cls_univ_eq_biUnion part hcov j]
  unfold dg
  have : nbIn X v ((range k).biUnion fun i => cls part (P i) j) =
      (range k).biUnion fun i => nbIn X v (cls part (P i) j) := by
    ext z; simp only [mem_nbIn, mem_biUnion]; tauto
  rw [this, card_biUnion]
  intro a ha b hb hab
  refine disjoint_left.2 fun z h1 h2 => ?_
  exact disjoint_left.1 (hdisjP a (mem_range.1 ha) b (mem_range.1 hb) hab)
    (cls_subset _ _ _ (mem_nbIn.1 h1).1) (cls_subset _ _ _ (mem_nbIn.1 h2).1)

theorem card_cls_univ_sum (part : V → Fin 3) (hcov : ∀ v, ∃ i < k, v ∈ P i)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) (j : Fin 3) :
    #(cls part univ j) = ∑ i ∈ range k, #(cls part (P i) j) := by
  rw [cls_univ_eq_biUnion part hcov j, card_biUnion]
  intro a ha b hb hab
  exact disjoint_left.2 fun z h1 h2 => disjoint_left.1
    (hdisjP a (mem_range.1 ha) b (mem_range.1 hb) hab) (cls_subset _ _ _ h1) (cls_subset _ _ _ h2)

theorem P_eq_biUnion_cls (part : V → Fin 3) (S : Finset V) :
    S = (univ : Finset (Fin 3)).biUnion fun j => cls part S j := by
  ext v
  simp only [cls, mem_biUnion, mem_univ, mem_filter, true_and]
  exact ⟨fun h => ⟨part v, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

theorem dg_P_le_sum (part : V → Fin 3) (X : Finset (Sym2 V)) (v : V) (S : Finset V) :
    dg X v S ≤ ∑ j : Fin 3, dg X v (cls part S j) := by
  conv_lhs => rw [P_eq_biUnion_cls part S]
  unfold dg
  have : nbIn X v ((univ : Finset (Fin 3)).biUnion fun j => cls part S j) =
      (univ : Finset (Fin 3)).biUnion fun j => nbIn X v (cls part S j) := by
    ext z; simp only [mem_nbIn, mem_biUnion]; tauto
  rw [this]
  exact card_biUnion_le

theorem codeg_P_le_sum (part : V → Fin 3) (X : Finset (Sym2 V)) (x y : V) (S : Finset V) :
    codeg X x y S ≤ ∑ j : Fin 3, codeg X x y (cls part S j) := by
  unfold codeg
  have : nbIn X x S ∩ nbIn X y S = (univ : Finset (Fin 3)).biUnion
      fun j => nbIn X x (cls part S j) ∩ nbIn X y (cls part S j) := by
    ext z
    simp only [mem_inter, mem_nbIn, mem_biUnion, mem_univ, true_and, cls, mem_filter]
    constructor
    · rintro ⟨⟨hz, h1⟩, -, h2⟩; exact ⟨part z, ⟨⟨hz, rfl⟩, h1⟩, ⟨hz, rfl⟩, h2⟩
    · rintro ⟨j, ⟨⟨hz, -⟩, h1⟩, -, h2⟩; exact ⟨⟨hz, h1⟩, hz, h2⟩
  rw [this]
  exact card_biUnion_le

/-- An edge from a vertex outside `P i` into `P i` is a crossing edge. -/
theorem mem_crossK_of {E : Finset (Sym2 V)} (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    {i : ℕ} (hi : i < k) {x z : V} (hx : x ∉ P i) (hz : z ∈ P i) (he : s(x, z) ∈ E) :
    s(x, z) ∈ crossK P k E := by
  refine mem_filter.2 ⟨he, fun t ht hall => ?_⟩
  have hxt := hall x (Sym2.mem_mk_left _ _)
  have hzt := hall z (Sym2.mem_mk_right _ _)
  by_cases hti : t = i
  · subst hti; exact hx hxt
  · exact disjoint_left.1 (hdisjP t ht i hi hti) hzt hz

theorem not_mem_crossK_of {E : Finset (Sym2 V)} {i : ℕ} (hi : i < k) {x z : V} (hx : x ∈ P i)
    (hz : z ∈ P i) : s(x, z) ∉ crossK P k E := by
  intro h
  refine (mem_filter.1 h).2 i hi fun w hw => ?_
  rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption

end Cells

end BKLOT
