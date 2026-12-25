/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ThetaTmpl
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Template facts for the degree transfer gadget, and the relabelling of its roots

* A copy vertex of a two-sided block has exactly one neighbour of each other class on the other
  side (checked by `decide`).
* `tau j₁` is the permutation of `ℕ` moving the two roots `w¹_{j₁}` and `w²_{j₁}` of `θ(D_{x,y})`
  (numbers `j₁` and `3 + j₁` among the vertices `0, …, 8` of `K₃(3)`) to `0` and `1`, and fixing
  every number from `9` on.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace Theta

/-- A copy vertex of a two-sided block has as many neighbours of each other class on the other
side. -/
theorem tmpl_other : ∀ (j₁ j₂ : Fin 3), j₁ ≠ j₂ → ∀ u : Fin 8, 2 ≤ u.val → ∀ c c' : Fin 3,
    c ≠ tcl j₁ j₂ u → c' ≠ tcl j₁ j₂ u →
    #(univ.filter fun v => s(u, v) ∈ tmpl false j₁ j₂ ∧ side false v ≠ side false u ∧
        tcl j₁ j₂ v = c) =
      #(univ.filter fun v => s(u, v) ∈ tmpl false j₁ j₂ ∧ side false v ≠ side false u ∧
        tcl j₁ j₂ v = c') := by
  decide

/-- Moves the roots `j₁` and `3 + j₁` to `0` and `1`. -/
def tau (j₁ : Fin 3) : Equiv.Perm ℕ := (Equiv.swap 0 j₁.val).trans (Equiv.swap 1 (3 + j₁.val))

theorem tau_root₀ (j₁ : Fin 3) : tau j₁ j₁.val = 0 := by
  revert j₁; decide

theorem tau_root₁ (j₁ : Fin 3) : tau j₁ (3 + j₁.val) = 1 := by
  revert j₁; decide

theorem tau_ge (j₁ : Fin 3) {x : ℕ} (hx : 9 ≤ x) : tau j₁ x = x := by
  have h0 : Equiv.swap 0 j₁.val x = x :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by have := j₁.isLt; omega)
  have h1 : Equiv.swap 1 (3 + j₁.val) x = x :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by have := j₁.isLt; omega)
  simp only [tau, Equiv.trans_apply, h0, h1]

theorem tau_lt (j₁ : Fin 3) {x : ℕ} (hx : x < 9) : tau j₁ x < 9 := by
  have : ∀ y : Fin 9, ∀ j : Fin 3, tau j y.val < 9 := by
    decide
  exact this ⟨x, hx⟩ j₁

theorem tau_symm_ge (j₁ : Fin 3) {x : ℕ} (hx : 9 ≤ x) : (tau j₁).symm x = x := by
  rw [Equiv.symm_apply_eq, tau_ge j₁ hx]

theorem tau_symm_lt (j₁ : Fin 3) {x : ℕ} (hx : x < 9) : (tau j₁).symm x < 9 := by
  by_contra h
  push Not at h
  have := tau_ge j₁ h
  rw [Equiv.apply_symm_apply] at this
  omega

/-- Only the roots go below `2`. -/
theorem tau_lt_two (j₁ : Fin 3) {x : ℕ} (h : tau j₁ x < 2) : x = j₁.val ∨ x = 3 + j₁.val := by
  by_cases hx : x < 9
  · have : ∀ y : Fin 9, ∀ j : Fin 3, tau j y.val < 2 → y.val = j.val ∨ y.val = 3 + j.val := by
      decide
    exact this ⟨x, hx⟩ j₁ h
  · rw [tau_ge j₁ (by omega)] at h
    omega

end Theta

end BKLOT
