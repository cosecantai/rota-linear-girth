/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegHost

/-!
# The degree transfer (Proposition 10.8(iii) of BKLOT, for triangles)

In `D₂ = θ(D^{j₁+1}_{x→y})`, a vertex `v` of the part `P a` has as many neighbours in the two cells of
`P b` of the classes other than its own, except that `x` has one neighbour too few of class
`j₁ + 1` and `y` one too many.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Theta

variable {k : ℕ}

/-- A block on the edge `wu` exists when the multiplicity is positive. -/
theorem exists_block_of_val {S : Finset ((KVert k × KVert k) × ℕ)} {w u : KVert k}
    (h : 0 < (mult S).val w u) : ∃ p ∈ S, p.1 = (w, u) ∨ p.1 = (u, w) := by
  unfold MG.val at h
  split_ifs at h with h1 h2
  · obtain ⟨p, hp⟩ := card_pos.1 h
    exact ⟨p, (mem_filter.1 hp).1, Or.inl (mem_filter.1 hp).2⟩
  · obtain ⟨p, hp⟩ := card_pos.1 h
    exact ⟨p, (mem_filter.1 hp).1, Or.inr (mem_filter.1 hp).2⟩
  · omega

/-- The endpoints of a block are in the support. -/
theorem kv_mem_supp {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ok S)
    {p : (KVert k × KVert k) × ℕ} (hp : p ∈ S) :
    kv p.1.1 ∈ supp (Th S) ∧ kv p.1.2 ∈ supp (Th S) := by
  have h0 : s(kv p.1.1, loc p.1 p.2 (cpy (same p.1) 1 p.1.2.2)) ∈ Th S := by
    rw [← loc_zero p.1 p.2]
    exact mk_mem_Th hp ((tmpl_nbr0 _ _ _ (hS p hp) _).2 rfl)
  have h1 : s(kv p.1.2, loc p.1 p.2 (cpy (same p.1) 0 p.1.1.2)) ∈ Th S := by
    rw [← loc_one p.1 p.2]
    exact mk_mem_Th hp ((tmpl_nbr1 _ _ _ (hS p hp) _).2 rfl)
  exact ⟨mem_supp.2 ⟨_, h0, Sym2.mem_mk_left _ _⟩, mem_supp.2 ⟨_, h1, Sym2.mem_mk_left _ _⟩⟩

theorem kv_mem_supp_of_val {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ok S) {w u : KVert k}
    (h : 0 < (mult S).val w u) : kv w ∈ supp (Th S) := by
  obtain ⟨p, hp, hpe | hpe⟩ := exists_block_of_val h
  · have := (kv_mem_supp hS hp).1
    rwa [hpe] at this
  · have := (kv_mem_supp hS hp).2
    rwa [hpe] at this

theorem dMG_val_root₀ : ∀ j₁ : Fin 3, (dMG j₁).val (0, j₁) (0, j₁ + 1) = 1 := by
  unfold MG.val dMG
  decide

theorem root₀_mem_supp (j₁ : Fin 3) : j₁.val ∈ supp (Th (S₂ j₁)) := by
  rw [← kv_root₀]
  refine kv_mem_supp_of_val (ord_bl _ _).ok (u := (0, j₁ + 1)) ?_
  rw [mult_zero_sub, dMG_val_root₀]
  norm_num

theorem root₁_mem_supp (j₁ : Fin 3) : 3 + j₁.val ∈ supp (Th (S₂ j₁)) := by
  rw [← kv_root₁]
  refine kv_mem_supp_of_val (ord_bl _ _).ok (u := (2, j₁ + 1)) ?_
  rw [mult_zero_sub, dMG_val_y]
  simp

/-- Membership of the image of a labelled vertex in a cell of the part `b`. -/
theorem IsEmb.mem_cls_b {part : W → Fin 3} {P : ℕ → Finset W} {a b : ℕ}
    (hab : Disjoint (P a) (P b)) {S₀ : Finset ((KVert 3 × KVert 3) × ℕ)} {f : ℕ → W}
    (hf : IsEmb part (Pab P a b) S₀ f) {S : Finset ((KVert 3 × KVert 3) × ℕ)} (hS : S ⊆ S₀)
    (c : Fin 3) : ∀ y ∈ supp (Th S), ∀ v : KVert 3, glab (k := 3) y = some v →
      (f y ∈ cls part (P b) c ↔ (v.1 : ℕ) = 2 ∧ v.2 = c) := by
  intro y hy v hv
  have hfy := hf.lab y (supp_mono (Th_mono hS) hy) v hv
  simp only [cell, Pab] at hfy
  constructor
  · intro h
    by_cases h2 : (v.1 : ℕ) = 2
    · rw [if_pos h2] at hfy
      exact ⟨h2, (part_of_mem_cls hfy).symm.trans (part_of_mem_cls h)⟩
    · rw [if_neg h2] at hfy
      exact absurd (cls_subset _ _ _ h) (disjoint_left.1 hab (cls_subset _ _ _ hfy))
  · rintro ⟨h2, rfl⟩
    rwa [if_pos h2] at hfy

theorem sum_filter_eq_single (g : KVert 3 → ℕ) (c : Fin 3) :
    ∑ u ∈ univ.filter (fun u : KVert 3 => (u.1 : ℕ) = 2 ∧ u.2 = c), g u = g (2, c) := by
  rw [show (univ.filter fun u : KVert 3 => (u.1 : ℕ) = 2 ∧ u.2 = c) = {(2, c)} by
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · rintro ⟨h1, h2⟩
      exact Prod.ext (Fin.ext h1) h2
    · rintro rfl
      exact ⟨rfl, rfl⟩]
  exact sum_singleton _ _

theorem ind_x : ∀ j c c' : Fin 3, c ≠ j → c' ≠ j →
    (if c = j + 2 then 1 else 0) + (if c = j + 1 then 1 else 0) =
      (if c' = j + 2 then 1 else 0) + (if c' = j + 1 then 1 else 0) := by decide

end Theta

end BKLOT
