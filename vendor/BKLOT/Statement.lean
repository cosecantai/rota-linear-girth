/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PartiteFractional.Numerics

/-!
# Corollary 1.6 of Barber–Kühn–Lo–Osthus–Taylor for triangles: statements

B. Barber, D. Kühn, A. Lo, D. Osthus and A. Taylor, *Clique decompositions of multipartite graphs
and completion of Latin squares*, J. Combin. Theory Ser. A 151 (2017), arXiv:1603.01043.

For `r = 3`, Corollary 1.6 says: for every `ε > 0` and all large `n`, every `K₃`-divisible
tripartite graph with parts of size `n` and minimum partite degree at least `(δ̂*_{K₃} + ε) n`
has a `K₃`-decomposition, where `δ̂*_{K₃}` is the fractional decomposition threshold.

Here `FracThresholdLE δ` says `δ̂*_{K₃} ≤ δ` (for every `ε > 0`, all large `K₃`-divisible
tripartite graphs with minimum partite degree at least `(δ + ε) n` have a fractional
decomposition), and `Cor16 δ` is the conclusion of Corollary 1.6 with `δ` in place of
`δ̂*_{K₃}`. The fractional threshold bound `δ̂*_{K₃} ≤ 0.769 - 1/20000` of Allsop, Bowtell,
Lesgourgues and Petrova (`ABLP.thm_1_3`) is `fracThresholdLE_ablp`.
-/

@[expose] public section

open SimpleGraph Finset ABLP

namespace BKLOT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A triangle decomposition of `G`: triangles of `G`, pairwise sharing at most one vertex,
whose edges cover every edge of `G`. -/
def IsTriangleDecomp (G : SimpleGraph V) [DecidableRel G.Adj] (D : Finset (Finset V)) : Prop :=
  D ⊆ G.cliqueFinset 3 ∧ (∀ s ∈ D, ∀ t ∈ D, s ≠ t → #(s ∩ t) ≤ 1) ∧
    ∀ e ∈ G.edgeFinset, ∃ t ∈ D, e ∈ edgesIn G t

/-- The hypotheses shared by the statements: `G` is a `K₃`-divisible tripartite graph with parts
of size `n` and minimum partite degree at least `δ n`. -/
def IsDenseDivisible (G : SimpleGraph V) [DecidableRel G.Adj] (part : V → Fin 3) (n : ℕ)
    (δ : ℝ) : Prop :=
  IsTripartite G part ∧ IsK3Divisible G part ∧ (∀ i, #{v | part v = i} = n) ∧
    ∀ v (i : Fin 3), i ≠ part v → δ * n ≤ (#{u | part u = i ∧ G.Adj v u} : ℝ)

/-- `δ̂*_{K₃} ≤ δ`: for every `ε > 0`, every large `K₃`-divisible tripartite graph with parts of
size `n` and minimum partite degree at least `(δ + ε) n` has a fractional triangle
decomposition. -/
def FracThresholdLE (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (part : W → Fin 3) (n : ℕ), n₀ ≤ n →
    IsDenseDivisible G part n (δ + ε) → ∃ w, IsFracTriangleDecomp G w

/-- The conclusion of Corollary 1.6 with threshold `δ`. -/
def Cor16 (δ : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (part : W → Fin 3) (n : ℕ), n₀ ≤ n →
    IsDenseDivisible G part n (δ + ε) → ∃ D, IsTriangleDecomp G D

/-- Allsop–Bowtell–Lesgourgues–Petrova: `δ̂*_{K₃} ≤ 0.769 - 1/20000`. -/
theorem fracThresholdLE_ablp : FracThresholdLE (769 / 1000 - 1 / 20000) := by
  intro ε hε
  refine ⟨0, fun W _ _ G _ part n _ ⟨hG, hdiv, hn, hδ⟩ => ?_⟩
  exact fracDecomp_of_gd (f := f44) (d := 231 / 1000 + 1 / 20000) hG hdiv hn
    (fun v i hi => by
      have := hδ v i hi
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith)
    (fun t _ => f44_mem t) (f44_antitone.antitoneOn _)
    (fun x y hy hyx hx hxy => prop_4_4 le_rfl hy hyx hx hxy)

end BKLOT
