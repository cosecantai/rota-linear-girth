/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Card

/-!
# The block template of the gadget `θ(K(N))` (Section 10.1 of BKLOT, for triangles)

For an edge `e = w^{i₁}_{j₁} w^{i₂}_{j₂}` of `K₃(k)`, the graph `θ(e)` consists of a copy `K_e` of
`K[W^{i₁}, W^{i₂}] - w^{i₁}_{j₁} w^{i₂}_{j₂}` together with the two edges joining each endpoint of `e`
to the copy of the other one. We describe it on the local vertex set `Fin 8`: `0` and `1` are the
endpoints, and `cpy same s j` is the copy of the vertex of class `j` on side `s` (the two sides are
identified when `i₁ = i₂`, the case `same`). All the local facts are checked by `decide`.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace Theta

/-- The copy of the class-`j` vertex on side `s`. -/
def cpy (same : Bool) (s : Fin 2) (j : Fin 3) : Fin 8 :=
  if same then ⟨2 + j, by omega⟩ else ⟨2 + 3 * s + j, by omega⟩

/-- The edges of `θ(e)` on the local vertices. -/
def tmpl (same : Bool) (j₁ j₂ : Fin 3) : Finset (Sym2 (Fin 8)) :=
  (((univ.filter fun jj : Fin 3 × Fin 3 => jj.1 ≠ jj.2).image
      fun jj => s(cpy same 0 jj.1, cpy same 1 jj.2)) \ {s(cpy same 0 j₁, cpy same 1 j₂)}) ∪
    {s(0, cpy same 1 j₂), s(1, cpy same 0 j₁)}

/-- The side of a local vertex. -/
def side (same : Bool) (u : Fin 8) : Fin 2 :=
  if same then 0 else if u = 1 ∨ 5 ≤ u.val then 1 else 0

/-- The class of a local vertex. -/
def tcl (j₁ j₂ : Fin 3) (u : Fin 8) : Fin 3 :=
  if u = 0 then j₁ else if u = 1 then j₂ else ⟨(u.val - 2) % 3, by omega⟩

theorem tmpl_loopless : ∀ (same : Bool) (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
    ∀ u v : Fin 8, s(u, v) ∈ tmpl same j₁ j₂ → u ≠ v := by decide

theorem tmpl_cross : ∀ (same : Bool) (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
    ∀ u v : Fin 8, s(u, v) ∈ tmpl same j₁ j₂ → tcl j₁ j₂ u ≠ tcl j₁ j₂ v := by decide

/-- Every edge has a copy vertex. -/
theorem tmpl_big : ∀ (same : Bool) (j₁ j₂ : Fin 3),
    ∀ u v : Fin 8, s(u, v) ∈ tmpl same j₁ j₂ → 2 ≤ u.val ∨ 2 ≤ v.val := by decide

theorem tmpl_nbr0 : ∀ (same : Bool) (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
    ∀ v : Fin 8, s(0, v) ∈ tmpl same j₁ j₂ ↔ v = cpy same 1 j₂ := by decide

theorem tmpl_nbr1 : ∀ (same : Bool) (j₁ j₂ : Fin 3), j₁ ≠ j₂ →
    ∀ v : Fin 8, s(1, v) ∈ tmpl same j₁ j₂ ↔ v = cpy same 0 j₁ := by decide

theorem two_le_cpy : ∀ (same : Bool) (s : Fin 2) (j : Fin 3), 2 ≤ (cpy same s j).val := by decide

theorem tcl_cpy : ∀ (j₁ j₂ : Fin 3) (same : Bool) (s : Fin 2) (j : Fin 3),
    tcl j₁ j₂ (cpy same s j) = j := by decide

theorem side_cpy : ∀ (same : Bool) (s : Fin 2) (j : Fin 3),
    side same (cpy same s j) = if same then 0 else s := by decide

theorem side_zero : ∀ same : Bool, side same 0 = 0 := by decide

theorem side_one : ∀ same : Bool, side same 1 = if same then 0 else 1 := by decide

theorem tcl_zero (j₁ j₂ : Fin 3) : tcl j₁ j₂ 0 = j₁ := rfl

theorem tcl_one (j₁ j₂ : Fin 3) : tcl j₁ j₂ 1 = j₂ := rfl

/-- A copy vertex has at most two neighbours. -/
theorem tmpl_deg_le : ∀ (same : Bool) (j₁ j₂ : Fin 3), j₁ ≠ j₂ → ∀ u : Fin 8, 2 ≤ u.val →
    #(univ.filter fun v => s(u, v) ∈ tmpl same j₁ j₂) ≤ 2 := by decide

/-- A copy vertex has the same number of neighbours in the two other classes. -/
theorem tmpl_div : ∀ (same : Bool) (j₁ j₂ : Fin 3), j₁ ≠ j₂ → ∀ u : Fin 8, 2 ≤ u.val →
    #(univ.filter fun v => s(u, v) ∈ tmpl same j₁ j₂ ∧ tcl j₁ j₂ v = tcl j₁ j₂ u + 1) =
      #(univ.filter fun v => s(u, v) ∈ tmpl same j₁ j₂ ∧ tcl j₁ j₂ v = tcl j₁ j₂ u + 2) := by
  decide

/-- Local balance at a copy vertex: the same number of neighbours on its own side in the two other
classes. -/
theorem tmpl_loc : ∀ (same : Bool) (j₁ j₂ : Fin 3), j₁ ≠ j₂ → ∀ u : Fin 8, 2 ≤ u.val →
    #(univ.filter fun v => s(u, v) ∈ tmpl same j₁ j₂ ∧ side same v = side same u ∧
        tcl j₁ j₂ v = tcl j₁ j₂ u + 1) =
      #(univ.filter fun v => s(u, v) ∈ tmpl same j₁ j₂ ∧ side same v = side same u ∧
        tcl j₁ j₂ v = tcl j₁ j₂ u + 2) := by
  decide

/-- **(10.4)**, the edges of `θ(e)` from side `0` to side `1`. -/
theorem tmpl_count01 : ∀ (j₁ j₂ : Fin 3), j₁ ≠ j₂ → ∀ x y : Fin 3, x ≠ y →
    #(univ.filter fun p : Fin 8 × Fin 8 => s(p.1, p.2) ∈ tmpl false j₁ j₂ ∧
        side false p.1 = 0 ∧ tcl j₁ j₂ p.1 = x ∧ side false p.2 = 1 ∧ tcl j₁ j₂ p.2 = y) =
      if x = j₁ ∧ y = j₂ then 2 else 1 := by
  decide

/-- **(10.4)**, the edges of `θ(e)` from side `1` to side `0`. -/
theorem tmpl_count10 : ∀ (j₁ j₂ : Fin 3), j₁ ≠ j₂ → ∀ x y : Fin 3, x ≠ y →
    #(univ.filter fun p : Fin 8 × Fin 8 => s(p.1, p.2) ∈ tmpl false j₁ j₂ ∧
        side false p.1 = 1 ∧ tcl j₁ j₂ p.1 = x ∧ side false p.2 = 0 ∧ tcl j₁ j₂ p.2 = y) =
      if x = j₂ ∧ y = j₁ then 2 else 1 := by
  decide

end Theta

end BKLOT
