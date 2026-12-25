/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.TransformerClass

/-!
# Expansions and attachments (Section 6 of Barber–Kühn–Lo–Osthus–Taylor, for triangles)

Let `G` be a tripartite edge set on `ℕ` with classes `c` and vertices below `β`. Above `β` we
place, writing `k`-th slots of three:

* the copy `κ x = β + 3x` of each vertex `x`;
* the expansion vertices `u e j = β + 3 ⟪e, j⟫ + 1` of each edge `e` and class `j`;
* the attached vertices `a e j = u e j + 1`,

where `⟪e, j⟫ = Nat.pair (pairCode e) j`. The *expansion* `Gin` of the copy of `G` replaces each
copied edge `κ x κ y` by the path `κ x – u e (c y) – u e t – u e (c x) – κ y` (`t` the third class),
and the *attachment* `Gatt` adds to `G` a triangle `{x_e, a e (c y_e), a e t}` at the smaller end
`x_e` of each edge `e = x_e y_e`. The map `φ₁` sending `κ x ↦ x`, `u e (c x_e) ↦ x_e` and
`u e j ↦ a e j` otherwise identifies `Gin` onto `Gatt` (Fact 6.3).
-/

@[expose] public section

open Finset

namespace BKLOT

/-- The third class. -/
def third (i j : Fin 3) : Fin 3 := -(i + j)

theorem third_comm (i j : Fin 3) : third i j = third j i := by unfold third; rw [add_comm]

/-- The smaller end of an edge. -/
def lo : Sym2 ℕ → ℕ := Sym2.lift ⟨fun x y => min x y, fun x y => min_comm x y⟩

/-- The larger end of an edge. -/
def hi : Sym2 ℕ → ℕ := Sym2.lift ⟨fun x y => max x y, fun x y => max_comm x y⟩

@[simp] theorem lo_mk (x y : ℕ) : lo s(x, y) = min x y := rfl
@[simp] theorem hi_mk (x y : ℕ) : hi s(x, y) = max x y := rfl

theorem mk_lo_hi (e : Sym2 ℕ) : s(lo e, hi e) = e := by
  induction e using Sym2.ind with
  | _ x y => rw [lo_mk, hi_mk, mk_min_max]

theorem lo_mem (e : Sym2 ℕ) : lo e ∈ e := by
  have := Sym2.mem_mk_left (lo e) (hi e)
  rwa [mk_lo_hi] at this

theorem hi_mem (e : Sym2 ℕ) : hi e ∈ e := by
  have := Sym2.mem_mk_right (lo e) (hi e)
  rwa [mk_lo_hi] at this

/-- The data of an expansion: the edges, their classes and the base above all their vertices. -/
structure EInput where
  /-- The edges. -/
  G : Finset (Sym2 ℕ)
  /-- The classes. -/
  c : ℕ → Fin 3
  /-- All vertices of `G` are below `β`. -/
  β : ℕ

namespace EInput

variable (J : EInput)

/-- The copy of a vertex. -/
def κ (x : ℕ) : ℕ := J.β + 3 * x

/-- The slot of an edge and a class. -/
def slot (e : Sym2 ℕ) (j : Fin 3) : ℕ := Nat.pair (pairCode e) j

/-- The expansion vertices. -/
def u (e : Sym2 ℕ) (j : Fin 3) : ℕ := J.β + 3 * slot e j + 1

/-- The attached vertices. -/
def a (e : Sym2 ℕ) (j : Fin 3) : ℕ := J.β + 3 * slot e j + 2

/-- The class of the other end of `e` from `lo e`. -/
def chi (e : Sym2 ℕ) : Fin 3 := J.c (hi e)

/-- The class of `lo e`. -/
def clo (e : Sym2 ℕ) : Fin 3 := J.c (lo e)

/-- The expansion of the copy of one edge: the path
`κ lo – u (c hi) – u t – u (c lo) – κ hi`. -/
def expE (e : Sym2 ℕ) : Finset (Sym2 ℕ) :=
  {s(J.κ (lo e), J.u e (J.chi e)), s(J.u e (J.chi e), J.u e (third (J.clo e) (J.chi e))),
    s(J.u e (third (J.clo e) (J.chi e)), J.u e (J.clo e)), s(J.u e (J.clo e), J.κ (hi e))}

/-- The expansion `Gin` of the copy of `G`. -/
def Gin : Finset (Sym2 ℕ) := J.G.biUnion J.expE

/-- The triangle attached to an edge at its smaller end. -/
def attE (e : Sym2 ℕ) : Finset (Sym2 ℕ) :=
  {s(lo e, J.a e (J.chi e)), s(lo e, J.a e (third (J.clo e) (J.chi e))),
    s(J.a e (J.chi e), J.a e (third (J.clo e) (J.chi e)))}

/-- The attached triangles. -/
def Att : Finset (Sym2 ℕ) := J.G.biUnion J.attE

/-- The attachment `Gatt = G ∪ Att`. -/
def Gatt : Finset (Sym2 ℕ) := J.G ∪ J.Att

/-- The identification of `Gin` onto `Gatt`. -/
def φ₁ (v : ℕ) : ℕ :=
  if v < J.β then v
  else if (v - J.β) % 3 = 0 then (v - J.β) / 3
  else
    -- `v = u e j` with `⟪e, j⟫ = (v - β) / 3`; `e = s(p, q)` with `p ≤ q`
    let k := (v - J.β) / 3
    let p := (Nat.unpair (Nat.unpair k).1).1
    if ((Nat.unpair k).2 : ℕ) % 3 = (J.c p : ℕ) then p else v + 1

theorem κ_sub (x : ℕ) : J.κ x - J.β = 3 * x := by unfold κ; omega
theorem u_sub (e : Sym2 ℕ) (j : Fin 3) : J.u e j - J.β = 3 * slot e j + 1 := by unfold u; omega

theorem φ₁_κ (x : ℕ) : J.φ₁ (J.κ x) = x := by
  unfold φ₁
  rw [if_neg (by unfold κ; omega), κ_sub, if_pos (by omega)]
  omega

theorem unpair_slot (e : Sym2 ℕ) (j : Fin 3) :
    Nat.unpair (slot e j) = (pairCode e, (j : ℕ)) := by
  unfold slot; exact Nat.unpair_pair _ _

theorem lo_eq_unpair (e : Sym2 ℕ) : (Nat.unpair (pairCode e)).1 = lo e := by
  induction e using Sym2.ind with
  | _ x y => rw [pairCode_mk, Nat.unpair_pair, lo_mk]

theorem φ₁_u (e : Sym2 ℕ) (j : Fin 3) :
    J.φ₁ (J.u e j) = if j = J.clo e then lo e else J.a e j := by
  unfold φ₁
  rw [if_neg (by unfold u; omega), u_sub, if_neg (by omega)]
  simp only
  rw [show (3 * slot e j + 1) / 3 = slot e j by omega, unpair_slot, lo_eq_unpair]
  simp only [Nat.mod_eq_of_lt j.2]
  by_cases h : j = J.clo e
  · rw [if_pos (by rw [h]; rfl), if_pos h]
  · have h' : ¬ (j : ℕ) = (J.c (lo e) : ℕ) := fun h' => h (Fin.ext h')
    rw [if_neg h', if_neg h]
    unfold u a; omega

end EInput

end BKLOT
