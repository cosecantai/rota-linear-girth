/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.TransformerProps

/-!
# Classes of the vertices of the concrete transformer

The classes `c` of the vertices below `b` extend to the fresh vertices: `zv b s(x, y)` goes to the
third class `-(c x + c y)` and `sv b x i` to `c x + 1` (`i` even) or `c x + 2` (`i` odd). Every edge
of the transformer joins two different classes (`TInput.cross_T`), so the transformer is
tripartite and can be embedded class by class.
-/

@[expose] public section

open Finset

namespace BKLOT

theorem fin3_third_ne_left (a b : Fin 3) (h : a ≠ b) : -(a + b) ≠ a := by revert a b; decide
theorem fin3_third_ne_right (a b : Fin 3) (h : a ≠ b) : -(a + b) ≠ b := by revert a b; decide
theorem fin3_ne_add_one (a : Fin 3) : a ≠ a + 1 := by revert a; decide
theorem fin3_ne_add_two (a : Fin 3) : a ≠ a + 2 := by revert a; decide
theorem fin3_third_one (a : Fin 3) : -(a + (a + 1)) = a + 2 := by revert a; decide
theorem fin3_third_two (a : Fin 3) : -(a + (a + 2)) = a + 1 := by revert a; decide

namespace TInput

variable (I : TInput)

/-- The class of a vertex of the transformer. -/
def fcls (v : ℕ) : Fin 3 :=
  if v < I.b then I.c v
  else if v < I.b + I.b ^ 2 then -(I.c (Nat.unpair (v - I.b)).1 + I.c (Nat.unpair (v - I.b)).2)
  else if (Nat.unpair (v - I.b - I.b ^ 2)).2 % 2 = 0 then
    I.c (Nat.unpair (v - I.b - I.b ^ 2)).1 + 1
  else I.c (Nat.unpair (v - I.b - I.b ^ 2)).1 + 2

variable {I}

theorem fcls_lt {v : ℕ} (hv : v < I.b) : I.fcls v = I.c v := by
  unfold fcls; rw [if_pos hv]

theorem fcls_zv {x y : ℕ} (hx : x < I.b) (hy : y < I.b) :
    I.fcls (zv I.b s(x, y)) = -(I.c x + I.c y) := by
  have hlt := pairCode_lt hx hy
  unfold fcls zv
  rw [if_neg (by omega), if_pos (by omega), show I.b + pairCode s(x, y) - I.b = pairCode s(x, y)
    by omega, pairCode_mk, Nat.unpair_pair]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, add_comm]

theorem fcls_sv (x i : ℕ) :
    I.fcls (sv I.b x i) = if i % 2 = 0 then I.c x + 1 else I.c x + 2 := by
  unfold fcls sv
  rw [if_neg (by omega), if_neg (by omega),
    show I.b + I.b ^ 2 + Nat.pair x i - I.b - I.b ^ 2 = Nat.pair x i by omega, Nat.unpair_pair]

theorem fcls_E (x j : ℕ) : I.fcls (I.E x j) = I.c x + 1 := by
  rw [E, fcls_sv, if_pos (by omega)]

theorem fcls_O (x j : ℕ) : I.fcls (I.O x j) = I.c x + 2 := by
  rw [O, fcls_sv, if_neg (by omega)]

variable (hI : I.Valid)
include hI

theorem fcls_S {x w : ℕ} (hw : w ∈ I.toTData.S x) :
    I.fcls w = I.c x + 1 ∨ I.fcls w = I.c x + 2 := by
  obtain ⟨i, -, rfl⟩ := (mem_S hI).1 hw
  rw [fcls_sv]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem fcls_φ {x : ℕ} (hx : x ∈ supp I.H) : I.fcls (I.φ x) = I.fcls x := by
  rw [fcls_lt (hI.φ_lt_b x hx), fcls_lt (hI.lt_b x hx), hI.φ_cls x hx]

theorem fcls_zv_ne {e : Sym2 ℕ} (he : e ∈ I.H) {x : ℕ} (hxe : x ∈ e) :
    I.fcls (zv I.b e) ≠ I.fcls x := by
  induction e using Sym2.ind with
  | _ p q =>
    have hp := hI.lt_b p (mem_supp.2 ⟨_, he, Sym2.mem_mk_left _ _⟩)
    have hq := hI.lt_b q (mem_supp.2 ⟨_, he, Sym2.mem_mk_right _ _⟩)
    rw [fcls_zv hp hq]
    have hpq := hI.cross p q he
    rcases Sym2.mem_iff.1 hxe with rfl | rfl
    · rw [fcls_lt hp]; exact fin3_third_ne_left _ _ hpq
    · rw [fcls_lt hq]; exact fin3_third_ne_right _ _ hpq

/-- **Every edge of the transformer joins two different classes.** -/
theorem cross_T {u v : ℕ} (h : s(u, v) ∈ I.toTData.T I.H) : I.fcls u ≠ I.fcls v := by
  have hx_cls : ∀ {x}, x ∈ supp I.H → I.fcls x = I.c x := fun hx => fcls_lt (hI.lt_b _ hx)
  -- the classes of the two ends of an edge `s(p, q)` differ, symmetrically
  suffices key : ∀ f ∈ I.toTData.T I.H, ∀ p q, f = s(p, q) → I.fcls p ≠ I.fcls q from
    key _ h u v rfl
  intro f hf p q hpq
  rcases (mem_T hI).1 hf with ⟨x, hx, e, he, hxe, rfl⟩ | ⟨x, hx, e, he, hxe, rfl⟩ |
    ⟨x, hx, w, hw, (rfl | rfl)⟩ | ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩
  · have := fcls_zv_ne hI he hxe
    rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this.symm
    · exact this
  · have := fcls_zv_ne hI he hxe
    rw [← fcls_φ hI hx] at this
    rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this.symm
    · exact this
  · have hne : I.fcls x ≠ I.fcls w := by
      rw [hx_cls hx]
      rcases fcls_S hI hw with h | h <;> rw [h]
      · exact fin3_ne_add_one _
      · exact fin3_ne_add_two _
    rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  · have hne : I.fcls (I.φ x) ≠ I.fcls w := by
      rw [fcls_φ hI hx, hx_cls hx]
      rcases fcls_S hI hw with h | h <;> rw [h]
      · exact fin3_ne_add_one _
      · exact fin3_ne_add_two _
    rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact hne.symm
  · have hne : ∀ g ∈ I.M₁ x, ∀ a b, g = s(a, b) → I.fcls a ≠ I.fcls b := by
      intro g hg a b hab
      have ha := a_le_s hI x
      rcases (mem_M₁ hI).1 hg with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, -, rfl⟩
      · have hy := (mem_nb hI).1 (y₂_mem hI hx hj)
        have hcls : I.fcls (zv I.b s(x, I.y₂ x j)) = I.c x + 1 := by
          rw [fcls_zv (hI.lt_b x hx) (hI.lt_b _ hy.1), hy.2.2, fin3_third_two]
        have : I.fcls (zv I.b s(x, I.y₂ x j)) ≠ I.fcls (I.O x j) := by
          rw [hcls, fcls_O]; exact fin3_add_one_ne _
        rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this
        · exact this.symm
      · have hy := (mem_nb hI).1 (y₁_mem hI hj)
        have hcls : I.fcls (zv I.b s(x, I.y₁ x j)) = I.c x + 2 := by
          rw [fcls_zv (hI.lt_b x hx) (hI.lt_b _ hy.1), hy.2.2, fin3_third_one]
        have : I.fcls (zv I.b s(x, I.y₁ x j)) ≠ I.fcls (I.E x j) := by
          rw [hcls, fcls_E]; exact (fin3_add_one_ne _).symm
        rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this
        · exact this.symm
      · have : I.fcls (I.E x j) ≠ I.fcls (I.O x j) := by
          rw [fcls_E, fcls_O]; exact fin3_add_one_ne _
        rcases Sym2.eq_iff.1 hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact this
        · exact this.symm
    exact hne _ hf p q hpq
  · obtain ⟨j, hj, rfl⟩ := (mem_M₂ hI).1 hf
    have : I.fcls (I.E x j) ≠ I.fcls (I.O x (swp j)) := by
      rw [fcls_E, fcls_O]; exact fin3_add_one_ne _
    rcases Sym2.eq_iff.1 hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact this
    · exact this.symm

end TInput

end BKLOT
