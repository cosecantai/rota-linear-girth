/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Transformer

/-!
# Concrete transformer data (Lemma 6.1 of Barber–Kühn–Lo–Osthus–Taylor, for triangles)

The input is a `K₃`-divisible tripartite edge set `H` on `ℕ` (classes `c : ℕ → Fin 3`), and an
identification map `φ`, with all vertices of `H` and of `φ(H)` below `b`. The fresh vertices are

* `zv b e = b + pairCode e` for the edges `e` of `H` (all below `b + b²`), and
* `sv b x i = b + b² + Nat.pair x i` for the vertices `x` of `H` and `i < 2s`, `s = 2b`,

so every fresh vertex of an edge comes before every fresh vertex of a vertex. Writing `E j` and
`O j` for `sv b x (2j)` and `sv b x (2j+1)`, the matching `M₁ x` joins the `z` of the edges from `x`
to the class `c x + 2` to the `O j`, the `z` of the edges to the class `c x + 1` to the `E j`
(`j < a`, the common number of these edges, by divisibility), and `E j` to `O j` for `a ≤ j < s`;
the matching `M₂ x` joins `E j` to `O (p j)`, where `p` swaps `2k` and `2k+1`.
-/

@[expose] public section

open Finset

namespace BKLOT

/-- An injective code for unordered pairs of naturals. -/
def pairCode : Sym2 ℕ → ℕ :=
  Sym2.lift ⟨fun x y => Nat.pair (min x y) (max x y), fun x y => by
    dsimp only
    rw [min_comm, max_comm]⟩

@[simp] theorem pairCode_mk (x y : ℕ) : pairCode s(x, y) = Nat.pair (min x y) (max x y) := rfl

theorem mk_min_max (x y : ℕ) : s(min x y, max x y) = s(x, y) := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, Sym2.eq_swap]

theorem pairCode_injective : Function.Injective pairCode := by
  intro e e' h
  induction e using Sym2.ind with
  | _ x y =>
    induction e' using Sym2.ind with
    | _ x' y' =>
      simp only [pairCode_mk] at h
      obtain ⟨h1, h2⟩ := Nat.pair_eq_pair.1 h
      rw [← mk_min_max x y, ← mk_min_max x' y', h1, h2]

theorem pairCode_lt {b x y : ℕ} (hx : x < b) (hy : y < b) : pairCode s(x, y) < b ^ 2 := by
  rw [pairCode_mk]
  refine (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left ?_ 2)
  have : max (min x y) (max x y) < b := max_lt (lt_of_le_of_lt (min_le_left _ _) hx) (max_lt hx hy)
  omega

/-- The fresh vertex of an edge. -/
def zv (b : ℕ) (e : Sym2 ℕ) : ℕ := b + pairCode e

/-- The fresh vertices of a vertex. -/
def sv (b x i : ℕ) : ℕ := b + b ^ 2 + Nat.pair x i

theorem sv_injective (b : ℕ) {x i y j : ℕ} (h : sv b x i = sv b y j) : x = y ∧ i = j := by
  unfold sv at h
  exact Nat.pair_eq_pair.1 (by omega : Nat.pair x i = Nat.pair y j)

theorem zv_lt_sv {b : ℕ} {e : Sym2 ℕ} (he : pairCode e < b ^ 2) (x i : ℕ) : zv b e < sv b x i := by
  unfold zv sv
  omega

/-- The input of a transformer: a tripartite edge set, its classes, the identification map and a
bound for the vertices of `H` and of `φ(H)`. -/
structure TInput where
  /-- The edges. -/
  H : Finset (Sym2 ℕ)
  /-- The classes. -/
  c : ℕ → Fin 3
  /-- The identification map. -/
  φ : ℕ → ℕ
  /-- All vertices of `H` and of `φ(H)` are below `b`. -/
  b : ℕ

namespace TInput

variable (I : TInput)

/-- The neighbours of `x` in class `i`. -/
def nb (x : ℕ) (i : Fin 3) : Finset ℕ := (supp I.H).filter fun y => s(x, y) ∈ I.H ∧ I.c y = i

/-- The conditions on the input. -/
structure Valid : Prop where
  loopless : ∀ e ∈ I.H, ¬ e.IsDiag
  cross : ∀ x y, s(x, y) ∈ I.H → I.c x ≠ I.c y
  divisible : ∀ x ∈ supp I.H, #(I.nb x (I.c x + 1)) = #(I.nb x (I.c x + 2))
  map_loopless : ∀ e ∈ I.H, ¬ (e.map I.φ).IsDiag
  map_inj : Set.InjOn (Sym2.map I.φ) I.H
  φ_ne : ∀ x ∈ supp I.H, ∀ y ∈ supp I.H, I.φ x ≠ y
  φ_cls : ∀ x ∈ supp I.H, I.c (I.φ x) = I.c x
  lt_b : ∀ x ∈ supp I.H, x < I.b
  φ_lt_b : ∀ x ∈ supp I.H, I.φ x < I.b

/-- The number of vertices of `S x` of each class. -/
def s : ℕ := 2 * I.b

/-- The even fresh vertices of `x` (class `c x + 1`). -/
def E (x j : ℕ) : ℕ := sv I.b x (2 * j)

/-- The odd fresh vertices of `x` (class `c x + 2`). -/
def O (x j : ℕ) : ℕ := sv I.b x (2 * j + 1)

/-- The swap `2k ↔ 2k + 1`. -/
def swp (j : ℕ) : ℕ := if j % 2 = 0 then j + 1 else j - 1

theorem swp_swp (j : ℕ) : swp (swp j) = j := by
  unfold swp; split_ifs <;> omega

theorem swp_ne (j : ℕ) : swp j ≠ j := by
  unfold swp; split_ifs <;> omega

theorem swp_lt {j : ℕ} (hj : j < I.s) : swp j < I.s := by
  unfold swp s at *; split_ifs <;> omega

/-- The neighbours of `x` towards the class `c x + 1`, enumerated. -/
noncomputable def y₁ (x : ℕ) (j : ℕ) : ℕ :=
  if h : j < #(I.nb x (I.c x + 1)) then ((I.nb x (I.c x + 1)).equivFin.symm ⟨j, h⟩ : ℕ) else 0

/-- The neighbours of `x` towards the class `c x + 2`, enumerated. -/
noncomputable def y₂ (x : ℕ) (j : ℕ) : ℕ :=
  if h : j < #(I.nb x (I.c x + 2)) then ((I.nb x (I.c x + 2)).equivFin.symm ⟨j, h⟩ : ℕ) else 0

/-- The number of neighbours of `x` towards each other class. -/
def a (x : ℕ) : ℕ := #(I.nb x (I.c x + 1))

/-- The first matching at `x`. -/
noncomputable def M₁ (x : ℕ) : Finset (Sym2 ℕ) :=
  (range (I.a x)).image (fun j => s(zv I.b s(x, I.y₂ x j), I.O x j)) ∪
    (range (I.a x)).image (fun j => s(zv I.b s(x, I.y₁ x j), I.E x j)) ∪
    ((range I.s).filter (I.a x ≤ ·)).image (fun j => s(I.E x j, I.O x j))

/-- The second matching at `x`. -/
def M₂ (x : ℕ) : Finset (Sym2 ℕ) := (range I.s).image fun j => s(I.E x j, I.O x (swp j))

/-- The transformer data. -/
noncomputable def toTData : TData where
  φ := I.φ
  z := zv I.b
  S x := (range (2 * I.s)).image (sv I.b x)
  M₁ := I.M₁
  M₂ := I.M₂
  R := supp I.H ∪ (supp I.H).image I.φ

end TInput

end BKLOT
