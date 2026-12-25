/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.AbsorberClass

/-!
# The size of the absorber

All vertices of the absorber lie below `absBound β h`, an explicit polynomial in the base `β` and
the number `h` of edges of each type, monotone in both. In particular the number of vertices of
the absorber is bounded in terms of `β` and the number of edges of `H` only.
-/

@[expose] public section

open Finset

namespace BKLOT

/-- `bnd` as a function of the base. -/
def bndF (x : ℕ) : ℕ := x + 3 * (x ^ 2 + 3) ^ 2 + 3

/-- `b ↦ b + 17 b²`. -/
def sqF (x : ℕ) : ℕ := x + 17 * x ^ 2

/-- The bound on the vertices of a `(G, M_h)`-transformer of base `x`. -/
def topF (x : ℕ) : ℕ := sqF (sqF (bndF x))

/-- The bound on the vertices of the absorber. -/
def absBound (β h : ℕ) : ℕ := topF (3 * (topF (3 * (β + 1 + 3 * h)) + h))

theorem bndF_mono : Monotone bndF := fun a b h => by unfold bndF; gcongr

theorem sqF_mono : Monotone sqF := fun a b h => by unfold sqF; gcongr

theorem topF_mono : Monotone topF := sqF_mono.comp (sqF_mono.comp bndF_mono)

theorem absBound_mono {β β' h h' : ℕ} (hβ : β ≤ β') (hh : h ≤ h') :
    absBound β h ≤ absBound β' h' :=
  topF_mono (Nat.mul_le_mul_left 3 (add_le_add (topF_mono (by omega)) hh))

namespace EInput

variable (J : EInput)

/-- The bound on the vertices of the absorber. -/
def topK : ℕ := J.JK.b₂ + 17 * J.JK.b₂ ^ 2

theorem topK_eq : J.topK = absBound J.β J.hA := rfl

theorem hA_le : J.hA ≤ #J.G := card_filter_le _ _

variable {J} {idx : Sym2 ℕ → ℕ} (hJ : J.Valid) (hM : J.JH.MValid J.MA idx)
include hJ hM

theorem below_absorber : Below J.topK (J.absorber idx) := by
  have hJH := JH_valid hJ
  have hMK := JK_mvalid hM
  have h1 : J.top ≤ J.topK := by
    have := J.top_le_JKβ
    have : J.JK.β ≤ J.JK.bnd := β_le_bnd'
    have : J.JK.bnd ≤ J.JK.b₂ := bnd_le_b₂'
    unfold topK
    omega
  have bt : Below J.top (J.JH.TG J.MA idx) := by unfold top; exact below_TG hJH hM
  unfold absorber
  exact ((bt.mono h1).union (below_TG J.JK_valid hMK)).union
    ((below_Mh hJH hM).mono (J.JHβ_le_top.trans h1)) |>.union (J.below_KA.mono (by
      have : J.JK.β ≤ J.JK.bnd := β_le_bnd'
      have : J.JK.bnd ≤ J.JK.b₂ := bnd_le_b₂'
      unfold topK
      omega))

/-- **The number of vertices of the absorber is bounded.** -/
theorem card_supp_absorber : #(supp (J.absorber idx)) ≤ absBound J.β J.hA := by
  rw [← topK_eq]
  refine (card_le_card fun v hv => ?_).trans (card_range _).le
  obtain ⟨f, hf, hvf⟩ := mem_supp.1 hv
  exact mem_range.2 (below_absorber hJ hM f hf v hvf)

/-- The absorber has no loops. -/
theorem absorber_loopless {e : Sym2 ℕ} (he : e ∈ J.absorber idx) : ¬ e.IsDiag := by
  induction e using Sym2.ind with
  | _ u v =>
    intro h
    rw [Sym2.mk_isDiag_iff] at h
    subst h
    exact cross_absorber hJ hM he rfl

end EInput

end BKLOT
