/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ExpansionDiv

/-!
# The canonical graph `M_h` and the identification `φ₂`

`M_h` (Section 6 of Barber–Kühn–Lo–Osthus–Taylor) is the expansion of the multigraph obtained from
a triangle `mv 0, mv 1, mv 2` by replacing each edge by `h` parallel edges. The parallel copy `k` of
the edge opposite to the class `t` expands through the vertices `wv t k j` (`j` a class):
`Mblock t k = {mv (t+1) – wv t k (t+2) – wv t k t – wv t k (t+1) – mv (t+2)}`.

Given an enumeration `idx` of the edges of `G` of each type (the type of `e` is the class missing
from `e`) onto `range h`, the map `φ₂` sending `κ x ↦ mv (c x)` and `u e j ↦ wv (typ e) (idx e) j`
identifies `Gin` onto `M_h`.
-/

@[expose] public section

open Finset

namespace BKLOT

/-- The data of `M_h`: hubs, expansion vertices, multiplicity and an enumeration of edges. -/
structure MData where
  /-- The three hubs. -/
  mv : Fin 3 → ℕ
  /-- The expansion vertices of the parallel copy `k` of the edge opposite to `t`. -/
  wv : Fin 3 → ℕ → Fin 3 → ℕ
  /-- The multiplicity. -/
  h : ℕ

namespace MData

variable (M : MData)

/-- One block of `M_h`. -/
def Mblock (t : Fin 3) (k : ℕ) : Finset (Sym2 ℕ) :=
  {s(M.mv (t + 1), M.wv t k (t + 2)), s(M.wv t k (t + 2), M.wv t k t),
    s(M.wv t k t, M.wv t k (t + 1)), s(M.wv t k (t + 1), M.mv (t + 2))}

/-- The graph `M_h`. -/
def Mh : Finset (Sym2 ℕ) := univ.biUnion fun t => (range M.h).biUnion (M.Mblock t)

end MData

theorem fin3_third_cases {a b : Fin 3} (hab : a ≠ b) :
    (a = third a b + 1 ∧ b = third a b + 2) ∨ (a = third a b + 2 ∧ b = third a b + 1) := by
  unfold third; revert a b; decide

namespace EInput

variable (J : EInput) (M : MData) (idx : Sym2 ℕ → ℕ)

/-- The type of an edge: the class it misses. -/
def typ (e : Sym2 ℕ) : Fin 3 := third (J.clo e) (J.chi e)

/-- The edge encoded by a slot. -/
def slotEdge (k : ℕ) : Sym2 ℕ := s((Nat.unpair (Nat.unpair k).1).1, (Nat.unpair (Nat.unpair k).1).2)

theorem slotEdge_slot (e : Sym2 ℕ) (j : Fin 3) : slotEdge (slot e j) = e := by
  unfold slotEdge
  rw [unpair_slot]
  induction e using Sym2.ind with
  | _ x y => rw [pairCode_mk, Nat.unpair_pair, mk_min_max]

/-- The identification of `Gin` onto `M_h`. -/
def φ₂ (v : ℕ) : ℕ :=
  if v < J.β then v
  else if (v - J.β) % 3 = 0 then M.mv (J.c ((v - J.β) / 3))
  else M.wv (J.typ (slotEdge ((v - J.β) / 3))) (idx (slotEdge ((v - J.β) / 3)))
    (toFin3 (Nat.unpair ((v - J.β) / 3)).2)

variable {J M idx}

theorem φ₂_κ (x : ℕ) : J.φ₂ M idx (J.κ x) = M.mv (J.c x) := by
  unfold φ₂
  rw [if_neg (by unfold κ; omega), κ_sub, if_pos (by omega)]
  congr 2; omega

theorem φ₂_u (e : Sym2 ℕ) (j : Fin 3) : J.φ₂ M idx (J.u e j) = M.wv (J.typ e) (idx e) j := by
  unfold φ₂
  rw [if_neg (by unfold u; omega), u_sub, if_neg (by omega),
    show (3 * slot e j + 1) / 3 = slot e j by omega, slotEdge_slot, unpair_slot, toFin3_val]

/-- The image of the expansion of one edge is its block of `M_h`. -/
theorem image_expE_φ₂ {e : Sym2 ℕ} (hcc : J.clo e ≠ J.chi e) :
    (J.expE e).image (Sym2.map (J.φ₂ M idx)) = M.Mblock (J.typ e) (idx e) := by
  unfold expE MData.Mblock
  simp only [image_insert, image_singleton, Sym2.map_mk, φ₂_κ, φ₂_u]
  have hlo : J.c (lo e) = J.clo e := rfl
  have hhi : J.c (hi e) = J.chi e := rfl
  rw [hlo, hhi]
  have ht : third (J.clo e) (J.chi e) = J.typ e := rfl
  rw [ht]
  rcases fin3_third_cases hcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← ht, ← h1, ← h2]
  · rw [← ht, ← h1, ← h2]
    ext f
    simp only [mem_insert, mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inl Sym2.eq_swap
    · rintro (rfl | rfl | rfl | rfl)
      · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
      · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact Or.inl Sym2.eq_swap

end EInput

end BKLOT
