/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Multigraph

/-!
# The degree transfer gadget `D^{j₂}_{x→y}` (Section 10.2 of BKLOT, for triangles)

`D₀` is a copy of `K₃(3)`: its parts are `W¹, W², W³` (here `0, 1, 2`), the first two labelled by the
part `U¹` of a `2`-partition and the third by `U²`. In `D_{x,y}` the vertex `w¹_{j₁}` is the root
`x` and `w²_{j₁}` the root `y`. For `j₂ = j₁ + 1` and `j₃ = j₁ + 2`, the subgraph `D^{j₂}_{x→y}`
has the six edges
`w¹_{j₂}w¹_{j₃}`, `w³_{j₂}w³_{j₃}`, `w¹_{j₁}w³_{j₃}`, `w¹_{j₃}w²_{j₁}`, `w¹_{j₁}w¹_{j₂}`,
`w²_{j₁}w³_{j₂}`
(two triangles once `x` and `y` are identified). It is `K₃`-divisible; in it `x` has one
neighbour in `U²`, of class `j₃`, and `y` has one, of class `j₂`, and the other vertices labelled
`U¹` have none. All facts are checked by `decide`.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace Theta

/-- The six edges of `D^{j₁+1}_{x→y}`. -/
def dEdges (j₁ : Fin 3) : List (KVert 3 × KVert 3) :=
  [((0, j₁ + 1), (0, j₁ + 2)), ((2, j₁ + 1), (2, j₁ + 2)), ((0, j₁), (2, j₁ + 2)),
    ((0, j₁ + 2), (1, j₁)), ((0, j₁), (0, j₁ + 1)), ((1, j₁), (2, j₁ + 1))]

/-- The multigraph of `D^{j₁+1}_{x→y}`, on ordered pairs with increasing classes. -/
def dMG (j₁ : Fin 3) : MG 3 := fun e =>
  if e.1.2 < e.2.2 ∧ ((e.1, e.2) ∈ dEdges j₁ ∨ (e.2, e.1) ∈ dEdges j₁) then 1 else 0

/-- The multigraph of `D_{x,y}`: every edge of `K₃(3)` once. -/
def oneMG : MG 3 := fun _ => 1

theorem dMG_le_one : ∀ (j₁ : Fin 3) (e : KVert 3 × KVert 3), dMG j₁ e ≤ 1 := by decide

theorem dMG_divisible : ∀ j₁ : Fin 3, (dMG j₁).Divisible := by
  unfold MG.Divisible MG.deg MG.val dMG
  decide

theorem oneMG_divisible : oneMG.Divisible := by
  unfold MG.Divisible MG.deg MG.val oneMG
  decide

/-- The root `x = w¹_{j₁}` has one neighbour in `U²`, of class `j₁ + 2`. -/
theorem dMG_val_x : ∀ (j₁ c : Fin 3),
    (dMG j₁).val (0, j₁) (2, c) = if c = j₁ + 2 then 1 else 0 := by
  unfold MG.val dMG
  decide

/-- The root `y = w²_{j₁}` has one neighbour in `U²`, of class `j₁ + 1`. -/
theorem dMG_val_y : ∀ (j₁ c : Fin 3),
    (dMG j₁).val (1, j₁) (2, c) = if c = j₁ + 1 then 1 else 0 := by
  unfold MG.val dMG
  decide

/-- The other vertices labelled `U¹` have no neighbour in `U²`. -/
theorem dMG_val_other : ∀ (j₁ : Fin 3) (v : KVert 3) (c : Fin 3), v.1 ≠ 2 → v ≠ (0, j₁) →
    v ≠ (1, j₁) → (dMG j₁).val v (2, c) = 0 := by
  unfold MG.val dMG
  decide

/-- In `D_{x,y}` every vertex has one neighbour in each cell of another class. -/
theorem oneMG_val : ∀ v u : KVert 3, v.2 ≠ u.2 → oneMG.val v u = 1 := by
  unfold MG.val oneMG
  decide

end Theta

end BKLOT
