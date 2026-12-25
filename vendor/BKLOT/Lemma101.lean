/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegExists

/-!
# A balancing graph (Lemma 10.1 of BKLOT, for triangles)

First find an edge balancing graph `B_e ⊆ G` (Proposition 10.7), then a degree balancing graph
`B_d` in `G - B_e` (Propositions 10.10 and 10.11). Their union `B` decomposes into triangles, is
locally balanced and has bounded maximum degree. For a `K₃`-divisible graph `H` edge-disjoint from
`B` whose degrees into the two other classes of every part differ by at most `D` (P2), the edge
balancing graph gives `B'_e ⊆ B_e` such that `H₁ = H ∪ B'_e` satisfies (Q2), and (Q3) with
`D + Δ(B_e)`; then the degree balancing graph gives `B'_d ⊆ B_d`, and `H ∪ B'_e ∪ B'_d` has, at every
vertex of a part `a`, the same degree into the two cells of a later part `b` of the classes other
than its own, while `B - (B'_e ∪ B'_d)` decomposes into triangles.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

open Theta

theorem dg_le_edeg (X : Finset (Sym2 W)) (x : W) (T : Finset W) : dg X x T ≤ edeg X x :=
  (card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, (mem_nbIn.1 hy).2⟩).trans
    (card_nbrs_le_edeg X x)

/-- The maximum degree of the edge balancing graph. -/
noncomputable def Δe (k N θ₁ θ₂ : ℕ) : ℕ :=
  (θ₁ + B₁ k N + 0 * B₁ k N) + (θ₂ + absBound (B₁ k N) (B₁ k N ^ 2) +
    nOpt k * (θ₁ + B₁ k N + 0 * B₁ k N) * absBound (B₁ k N) (B₁ k N ^ 2))

/-- The maximum degree of the degree balancing graph. -/
def Δd (k cm q θ₃ θ₄ : ℕ) : ℕ :=
  (θ₃ + BD + 2 * rookDeg k cm q * BD) + (θ₄ + absBound BD (BD ^ 2) +
    2 * (θ₃ + BD + 2 * rookDeg k cm q * BD) * absBound BD (BD ^ 2))

/-- **Lemma 10.1 for triangles**: a balancing graph. -/
theorem exists_balancing (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    (P : ℕ → Finset W) {k n N ℓ θ₁ θ₂ θ₃ θ₄ θr q σ c₀ cm D : ℕ} (w₀ : W)
    (hG3 : ∀ x y, G.Adj x y → part x ≠ part y)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hcover : ∀ j : Fin 3, cls part univ j = (range k).biUnion fun i => cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hN : ∀ I : MG k, I.Irreducible → I ≤ Ncst k N)
    (hσ : ∀ x (v : KVert k), part x ≠ v.2 → #((cell part P v).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hc₀ : ∀ v : KVert k, c₀ ≤ #(cell part P v)) (hcm : ∀ v : KVert k, #(cell part P v) ≤ cm)
    (hq : 0 < q) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθ₃ : 0 < θ₃) (hθ₄ : 0 < θ₄) (hθr : 0 < θr)
    (hroom₁ : 2 * (θ₁ + B₁ k N + 0 * B₁ k N) + 2 * ℓ * B₁ k N ^ 2 / θ₁ + B₁ k N <
      c₀ - 2 * (σ + 1))
    (hroom₂ : 4 * (θ₂ + absBound (B₁ k N) (B₁ k N ^ 2) +
        nOpt k * (θ₁ + B₁ k N + 0 * B₁ k N) * absBound (B₁ k N) (B₁ k N ^ 2)) +
      2 * (ℓ * nOpt k) * absBound (B₁ k N) (B₁ k N ^ 2) ^ 2 / θ₂ +
        absBound (B₁ k N) (B₁ k N ^ 2) <
      n - 4 * (k * σ + cm + (θ₁ + B₁ k N + 0 * B₁ k N)) - 4 - B₁ k N)
    (hroom₃ : 2 * (θ₃ + BD + 2 * rookDeg k cm q * BD) +
        2 * (3 * n * rookDeg k cm q) * BD ^ 2 / θ₃ + BD <
      c₀ - 2 * (σ + Δe k N θ₁ θ₂ + 1))
    (hroom₄ : 4 * (θ₄ + absBound BD (BD ^ 2) +
        2 * (θ₃ + BD + 2 * rookDeg k cm q * BD) * absBound BD (BD ^ 2)) +
      2 * (3 * n * rookDeg k cm q * 2) * absBound BD (BD ^ 2) ^ 2 / θ₄ +
        absBound BD (BD ^ 2) <
      n - 4 * (k * (σ + Δe k N θ₁ θ₂) + cm + (θ₃ + BD + 2 * rookDeg k cm q * BD)) - 4 - BD)
    (hroomr : 2 * (θr + 3 + (D + Δe k N θ₁ θ₂) * 3) +
        2 * (cm * (D + Δe k N θ₁ θ₂)) * 3 ^ 2 / θr + 3 < c₀ / q ^ 2 - 2)
    (hℓ : 9 * k ^ 2 * (3 * (D * cm)) ≤ ℓ) :
    ∃ B : Finset (Sym2 W), B ⊆ G.edgeFinset ∧ HasTriDecomp B ∧
      (∀ x, edeg B x ≤ Δe k N θ₁ θ₂ + Δd k cm q θ₃ θ₄) ∧
      (∀ i < k, ∀ x ∈ P i, ∀ j j', j ≠ part x → j' ≠ part x →
        dg B x (cls part (P i) j) = dg B x (cls part (P i) j')) ∧
      ∀ H : Finset (Sym2 W), Disjoint H B →
        (∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
          dg H v (cls part univ j) = dg H v (cls part univ j')) →
        (∀ (i : Fin k) (v : W) (j j' : Fin 3), j ≠ part v → j' ≠ part v →
          dg H v (cls part (P i) j) ≤ dg H v (cls part (P i) j') + D) →
        ∃ B' ⊆ B, HasTriDecomp (B \ B') ∧
          ∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin 3, c ≠ part v → c' ≠ part v →
            dg (H ∪ B') v (cls part (P b) c) = dg (H ∪ B') v (cls part (P b) c') := by
  classical
  -- the edge balancing graph
  obtain ⟨Be, hBeG, hBedec, hBedeg, hBeloc, hBebal⟩ := exists_edge_balancing G part P w₀ hG3
    hpart hcover hdisjP hN hσ hc₀ hcm hθ₁ hθ₂ hroom₁ hroom₂
  -- the degree balancing graph, in `G - B_e`
  set G₂ := delEdges G Be with hG₂
  have hσ₂ : ∀ x (a : ℕ), a < k → ∀ j : Fin 3, part x ≠ j →
      #((cls part (P a) j).filter fun w => ¬ G₂.Adj x w) ≤ σ + Δe k N θ₁ θ₂ := by
    intro x a ha j hx
    have hsub : (cls part (P a) j).filter (fun w => ¬ G₂.Adj x w) ⊆
        ((cls part (P a) j).filter fun w => ¬ G.Adj x w) ∪ univ.filter fun w => s(x, w) ∈ Be := by
      intro w hw
      obtain ⟨hwc, hw⟩ := mem_filter.1 hw
      by_cases hG : G.Adj x w
      · have : s(x, w) ∈ Be := by
          by_contra hn
          exact hw ⟨hG, hn⟩
        exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, this⟩)
      · exact mem_union_left _ (mem_filter.2 ⟨hwc, hG⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_))
    · exact hσ x (⟨a, ha⟩, j) hx
    · exact (card_nbrs_le_edeg Be x).trans (hBedeg x)
  obtain ⟨Bd, hBdG, hBddec, hBddeg, hBdloc, hBdbal⟩ := exists_degree_balancing G₂ part P
    (k := k) (n := n) (q := q) (θ₁ := θ₃) (θ₂ := θ₄) (θr := θr) (σ := σ + Δe k N θ₁ θ₂)
    (c₀ := c₀) (cm := cm) (D := D + Δe k N θ₁ θ₂) w₀
    (fun x y h => hG3 x y h.1) hpart hcover hdisjP hσ₂ (fun a ha j => hc₀ (⟨a, ha⟩, j))
    (fun a ha j => hcm (⟨a, ha⟩, j)) hq hθ₃ hθ₄ hθr hroom₃ hroom₄ hroomr
  have hBdBe : Disjoint Be Bd := by
    refine disjoint_left.2 fun e he he' => ?_
    exact (mem_edgeFinset_delEdges (hBdG he')).2 he
  have hBdG' : Bd ⊆ G.edgeFinset := fun e he => (mem_edgeFinset_delEdges (hBdG he)).1
  refine ⟨Be ∪ Bd, union_subset hBeG hBdG', hBedec.union hBddec hBdBe, fun x => ?_, ?_, ?_⟩
  · exact (edeg_union_le _ _ x).trans (Nat.add_le_add (hBedeg x) (hBddeg x))
  · intro i hi x hx j j' hj hj'
    rw [dg_union hBdBe, dg_union hBdBe, hBeloc i hi x hx j j' hj hj',
      hBdloc i hi x hx j j' hj hj']
  · intro H hHB hdivH hP2
    have hHBe : Disjoint H Be := hHB.mono_right subset_union_left
    have hHBd : Disjoint H Bd := hHB.mono_right subset_union_right
    obtain ⟨Be', hBe'sub, hBe'dec, g, hg⟩ := hBebal H D hHBe hdivH hP2 hℓ
    set H₁ := H ∪ Be' with hH₁
    have hH₁Bd : Disjoint H₁ Bd :=
      disjoint_union_left.2 ⟨hHBd, hBdBe.mono_left hBe'sub⟩
    -- (Q2) and (Q3) for `H₁`
    have hQ2 : ∀ a < k, ∀ b < k, a < b → ∀ j c c' : Fin 3, c ≠ j → c' ≠ j →
        eAB H₁ (cls part (P a) j) (cls part (P b) c) =
          eAB H₁ (cls part (P a) j) (cls part (P b) c') := by
      intro a ha b hb hab j c c' hc hc'
      have h1 := hg (⟨a, ha⟩, j) (⟨b, hb⟩, c) (fun h => by
        have := congrArg Fin.val h; simp at this; omega) (Ne.symm hc)
      have h2 := hg (⟨a, ha⟩, j) (⟨b, hb⟩, c') (fun h => by
        have := congrArg Fin.val h; simp at this; omega) (Ne.symm hc')
      exact h1.trans h2.symm
    have hdisjHBe' : Disjoint H Be' := hHBe.mono_right hBe'sub
    have hQ3 : ∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin 3, c ≠ part v →
        c' ≠ part v → dg H₁ v (cls part (P b) c) ≤
          dg H₁ v (cls part (P b) c') + (D + Δe k N θ₁ θ₂) := by
      intro a ha b hb hab v hv c c' hc hc'
      rw [dg_union hdisjHBe', dg_union hdisjHBe']
      have h1 := hP2 ⟨b, hb⟩ v c c' hc hc'
      have h2 := (dg_le_edeg Be' v (cls part (P b) c)).trans
        ((edeg_mono hBe'sub v).trans (hBedeg v))
      have h3 : dg H v (cls part (P b) c) ≤ dg H v (cls part (P b) c') + D := h1
      unfold Δe at h2 ⊢
      omega
    obtain ⟨Bd', hBd'sub, hBd'dec, hbal⟩ := hBdbal H₁ hH₁Bd hQ2 hQ3
    refine ⟨Be' ∪ Bd', union_subset_union hBe'sub hBd'sub, ?_, ?_⟩
    · have hset : (Be ∪ Bd) \ (Be' ∪ Bd') = (Be \ Be') ∪ (Bd \ Bd') := by
        ext e
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨h | h, hn⟩
          · exact Or.inl ⟨h, fun h' => hn (Or.inl h')⟩
          · exact Or.inr ⟨h, fun h' => hn (Or.inr h')⟩
        · rintro (⟨h, hn⟩ | ⟨h, hn⟩)
          · refine ⟨Or.inl h, ?_⟩
            rintro (h' | h')
            · exact hn h'
            · exact disjoint_left.1 hBdBe h (hBd'sub h')
          · refine ⟨Or.inr h, ?_⟩
            rintro (h' | h')
            · exact disjoint_left.1 hBdBe (hBe'sub h') h
            · exact hn h'
      rw [hset]
      exact hBe'dec.union hBd'dec (hBdBe.mono sdiff_subset sdiff_subset)
    · intro a ha b hb hab v hv c c' hc hc'
      have := hbal a ha b hb hab v hv c c' hc hc'
      rwa [hH₁, union_assoc] at this

end BKLOT
