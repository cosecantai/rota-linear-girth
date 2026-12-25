/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Statement
public import BKLOT.AbsTri

/-!
# From edge-set decompositions to the statement

A triangle decomposition of the edge set of `G` (in the sense of `BKLOT.HasTriDecomp`) is a
triangle decomposition of `G` in the sense of `BKLOT.IsTriangleDecomp`.
-/

@[expose] public section

open Finset SimpleGraph ABLP

namespace BKLOT

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem isTriangleDecomp_of_hasTriDecomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (h : HasTriDecomp G.edgeFinset) : ∃ D, IsTriangleDecomp G D := by
  obtain ⟨D, hD3, hDd, hDu⟩ := h
  have hsub : ∀ t ∈ D, triEdges t ⊆ G.edgeFinset := fun t ht => hDu ▸ subset_biUnion_of_mem _ ht
  have hpair : ∀ t ∈ D, ∀ x ∈ t, ∀ y ∈ t, x ≠ y → s(x, y) ∈ triEdges t := fun t _ x hx y hy hxy =>
    mem_triEdges.2 ⟨fun w hw => by rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption,
      by simpa using hxy⟩
  refine ⟨D, fun t ht => ?_, fun s hs t ht hst => ?_, fun e he => ?_⟩
  · rw [mem_cliqueFinset_iff]
    refine ⟨fun x hx y hy hxy => ?_, hD3 t ht⟩
    have := hsub t ht (hpair t ht x hx y hy hxy)
    rwa [mem_edgeFinset, mem_edgeSet] at this
  · by_contra hc
    push Not at hc
    obtain ⟨x, hx, y, hy, hxy⟩ := one_lt_card.1 hc
    have hxs := (mem_inter.1 hx).1
    have hxt := (mem_inter.1 hx).2
    have hys := (mem_inter.1 hy).1
    have hyt := (mem_inter.1 hy).2
    exact disjoint_left.1 (hDd hs ht hst) (hpair s hs x hxs y hys hxy) (hpair t ht x hxt y hyt hxy)
  · rw [← hDu] at he
    obtain ⟨t, ht, het⟩ := mem_biUnion.1 he
    refine ⟨t, ht, mem_filter.2 ⟨hDu ▸ mem_biUnion.2 ⟨t, ht, het⟩, (mem_triEdges.1 het).1⟩⟩

end BKLOT
