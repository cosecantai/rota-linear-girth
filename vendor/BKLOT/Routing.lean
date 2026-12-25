/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Rook
public import BKLOT.EmbeddingMany

/-!
# Routing surplus to deficit (the core of Lemma 10.9 of BKLOT)

Let every vertex `v` of a cell `C` carry a surplus `sur v` or a deficit `dfc v`, with equal totals.
Pair the units of surplus with the units of deficit, and join each pair `x, y` by a path
`x - w - y` in the rook graph on `C`; by the greedy embedding (Lemma 5.1/5.2) the paths can be
taken edge-disjoint. The set `E` of their directed edges `(x, w)`, `(w, y)` then satisfies
`out(v) + dfc v = in(v) + sur v` at every vertex: a transfer along `(u, w)` moves one unit from `u`
to `w`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The path `0 - 2 - 1`. -/
def pathA : Finset (Sym2 ℕ) := {s(0, 2), s(2, 1)}

theorem mem_pathA {u v : ℕ} : s(u, v) ∈ pathA ↔
    (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 2 ∧ v = 1) ∨ (u = 1 ∧ v = 2) := by
  simp only [pathA, mem_insert, mem_singleton, Sym2.eq_iff]
  tauto

theorem supp_pathA : supp pathA ⊆ {0, 1, 2} := by
  intro v hv
  obtain ⟨e, he, hve⟩ := mem_supp.1 hv
  simp only [pathA, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl <;> rcases Sym2.mem_iff.1 hve with rfl | rfl <;> simp

theorem natDegen_pathA : NatDegen 2 pathA := by
  intro v
  refine (card_le_card (t := {0, 1}) fun u hu => ?_).trans (by decide)
  obtain ⟨huv, h⟩ := mem_backNbrs.1 hu
  rw [mem_pathA] at h
  simp only [mem_insert, mem_singleton]
  omega

theorem touches_pathA : Touches 2 pathA := by
  intro e he
  simp only [pathA, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl
  · exact ⟨2, Sym2.mem_mk_right _ _, le_rfl⟩
  · exact ⟨2, Sym2.mem_mk_left _ _, le_rfl⟩

theorem loopless_pathA : ∀ e ∈ pathA, ¬ e.IsDiag := by
  intro e he
  simp only [pathA, mem_insert, mem_singleton] at he
  rcases he with rfl | rfl <;> simp

/-- The units of a weight on `C`. -/
def units (C : Finset W) (w : W → ℕ) : Finset (Σ _ : W, ℕ) := C.sigma fun v => range (w v)

theorem card_units (C : Finset W) (w : W → ℕ) : #(units C w) = ∑ v ∈ C, w v := by
  simp [units, card_sigma]

theorem card_units_fibre {C : Finset W} {w : W → ℕ} (hw : ∀ v, 0 < w v → v ∈ C) (v : W) :
    #((units C w).filter fun p => p.1 = v) = w v := by
  have : (units C w).filter (fun p => p.1 = v) = ({v} ∩ C).sigma fun v => range (w v) := by
    ext ⟨u, i⟩
    simp only [units, mem_filter, mem_sigma, mem_range, mem_inter, mem_singleton]
    constructor
    · rintro ⟨⟨hu, hi⟩, rfl⟩; exact ⟨⟨rfl, hu⟩, hi⟩
    · rintro ⟨⟨rfl, hu⟩, hi⟩; exact ⟨⟨hu, hi⟩, rfl⟩
  rw [this, card_sigma]
  by_cases hv : v ∈ C
  · rw [show ({v} ∩ C) = {v} from inter_eq_left.2 (singleton_subset_iff.2 hv), sum_singleton,
      card_range]
  · rw [show ({v} ∩ C) = ∅ by ext u; simp; rintro rfl; exact hv, sum_empty]
    by_contra h
    exact hv (hw v (Nat.pos_of_ne_zero (Ne.symm h)))

/-- The `i`-th unit, as a vertex. -/
noncomputable def unitAt (U : Finset (Σ _ : W, ℕ)) (w₀ : W) (i : ℕ) : W :=
  if h : i < #U then (U.equivFin.symm ⟨i, h⟩).val.1 else w₀

theorem card_unitAt (U : Finset (Σ _ : W, ℕ)) (w₀ v : W) :
    #((range #U).filter fun i => unitAt U w₀ i = v) = #(U.filter fun p => p.1 = v) := by
  refine card_bij (fun i hi => (U.equivFin.symm ⟨i, mem_range.1 (mem_filter.1 hi).1⟩).val)
    (fun i hi => ?_) (fun i hi i' hi' h => ?_) (fun p hp => ?_)
  · obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨(U.equivFin.symm _).property, ?_⟩
    rw [unitAt, dif_pos (mem_range.1 hi1)] at hi2
    exact hi2
  · have := U.equivFin.symm.injective (Subtype.ext h)
    exact congrArg Fin.val this
  · obtain ⟨hp, hpv⟩ := mem_filter.1 hp
    refine ⟨(U.equivFin ⟨p, hp⟩).val, mem_filter.2 ⟨mem_range.2 (U.equivFin _).isLt, ?_⟩, ?_⟩
    · rw [unitAt, dif_pos (U.equivFin _).isLt]
      simp [hpv]
    · simp

theorem unitAt_mem {U : Finset (Σ _ : W, ℕ)} {w₀ : W} {i : ℕ} (hi : i < #U) :
    ∃ p ∈ U, unitAt U w₀ i = p.1 :=
  ⟨_, (U.equivFin.symm ⟨i, hi⟩).property, by rw [unitAt, dif_pos hi]⟩

theorem pos_of_mem_units {C : Finset W} {w : W → ℕ} {p : Σ _ : W, ℕ} (hp : p ∈ units C w) :
    p.1 ∈ C ∧ 0 < w p.1 := by
  simp only [units, mem_sigma, mem_range] at hp
  exact ⟨hp.1, by omega⟩

end BKLOT
