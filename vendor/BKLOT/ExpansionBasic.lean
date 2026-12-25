/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Expansion

/-!
# Basic facts about the expansion vertices

The copies `κ x`, the expansion vertices `u e j` and the attached vertices `a e j` are pairwise
distinct (they differ modulo `3` above `β`, and the slots are injective), and all lie in
`[β, bnd)` for the explicit bound `bnd`.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace EInput

variable {J : EInput}

theorem slot_inj {e e' : Sym2 ℕ} {j j' : Fin 3} (h : slot e j = slot e' j') : e = e' ∧ j = j' := by
  unfold slot at h
  obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
  exact ⟨pairCode_injective h1, Fin.ext h2⟩

theorem κ_inj {x y : ℕ} (h : J.κ x = J.κ y) : x = y := by unfold κ at h; omega

theorem u_inj {e e' : Sym2 ℕ} {j j' : Fin 3} (h : J.u e j = J.u e' j') : e = e' ∧ j = j' := by
  unfold u at h; exact slot_inj (by omega)

theorem a_inj {e e' : Sym2 ℕ} {j j' : Fin 3} (h : J.a e j = J.a e' j') : e = e' ∧ j = j' := by
  unfold a at h; exact slot_inj (by omega)

theorem κ_ne_u (x : ℕ) (e : Sym2 ℕ) (j : Fin 3) : J.κ x ≠ J.u e j := by unfold κ u; omega
theorem κ_ne_a (x : ℕ) (e : Sym2 ℕ) (j : Fin 3) : J.κ x ≠ J.a e j := by unfold κ a; omega
theorem u_ne_a (e e' : Sym2 ℕ) (j j' : Fin 3) : J.u e j ≠ J.a e' j' := by unfold u a; omega

theorem κ_ge (x : ℕ) : J.β ≤ J.κ x := by unfold κ; omega
theorem u_ge (e : Sym2 ℕ) (j : Fin 3) : J.β ≤ J.u e j := by unfold u; omega
theorem a_ge (e : Sym2 ℕ) (j : Fin 3) : J.β ≤ J.a e j := by unfold a; omega

/-- A bound above all the new vertices. -/
def bnd (J : EInput) : ℕ := J.β + 3 * (J.β ^ 2 + 3) ^ 2 + 3

theorem κ_lt {x : ℕ} (hx : x < J.β) : J.κ x < J.bnd := by
  unfold κ bnd
  nlinarith

theorem slot_lt {e : Sym2 ℕ} (he : pairCode e < J.β ^ 2) (j : Fin 3) :
    slot e j < (J.β ^ 2 + 3) ^ 2 := by
  unfold slot
  refine (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left ?_ 2)
  have := j.2
  have : max (pairCode e) (j : ℕ) < J.β ^ 2 + 3 := max_lt (by omega) (by omega)
  omega

theorem u_lt {e : Sym2 ℕ} (he : pairCode e < J.β ^ 2) (j : Fin 3) : J.u e j < J.bnd := by
  have := slot_lt (J := J) he j
  unfold u bnd; omega

theorem a_lt {e : Sym2 ℕ} (he : pairCode e < J.β ^ 2) (j : Fin 3) : J.a e j < J.bnd := by
  have := slot_lt (J := J) he j
  unfold a bnd; omega

theorem mem_expE {e f : Sym2 ℕ} : f ∈ J.expE e ↔
    f = s(J.κ (lo e), J.u e (J.chi e)) ∨
    f = s(J.u e (J.chi e), J.u e (third (J.clo e) (J.chi e))) ∨
    f = s(J.u e (third (J.clo e) (J.chi e)), J.u e (J.clo e)) ∨
    f = s(J.u e (J.clo e), J.κ (hi e)) := by
  simp [expE]

theorem mem_attE {e f : Sym2 ℕ} : f ∈ J.attE e ↔
    f = s(lo e, J.a e (J.chi e)) ∨ f = s(lo e, J.a e (third (J.clo e) (J.chi e))) ∨
    f = s(J.a e (J.chi e), J.a e (third (J.clo e) (J.chi e))) := by
  simp [attE]

/-- The conditions on the expanded graph. -/
structure Valid (J : EInput) : Prop where
  loopless : ∀ e ∈ J.G, ¬ e.IsDiag
  cross : ∀ x y, s(x, y) ∈ J.G → J.c x ≠ J.c y
  lt_β : ∀ x ∈ supp J.G, x < J.β
  divisible : ∀ x ∈ supp J.G,
    #((supp J.G).filter fun y => s(x, y) ∈ J.G ∧ J.c y = J.c x + 1) =
      #((supp J.G).filter fun y => s(x, y) ∈ J.G ∧ J.c y = J.c x + 2)

end EInput

end BKLOT
