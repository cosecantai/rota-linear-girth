/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Statement
public import BKLOT.Vendor.ATPTransfer
public import BKLOT.Prop89
public import BKLOT.AbsTri

/-!
# From the fractional threshold to an approximate decomposition

If `δ̂*_{K₃} ≤ δ` (`FracThresholdLE δ`), then every large `K₃`-divisible tripartite edge set with
minimum partite degree at least `(δ + ε) n` has a fractional triangle decomposition, hence (by the
transfer theorem of Haxell and Rödl, `BKLOT.ATP.approx_decomposition_of_fractional`) a family of
edge-disjoint triangles covering all but `η n²` of its edges.
-/

@[expose] public section

open Finset SimpleGraph ABLP

namespace BKLOT

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The graph of an edge set. -/
noncomputable def graphOf (E : Finset (Sym2 W)) : SimpleGraph W := SimpleGraph.fromEdgeSet E

noncomputable instance (E : Finset (Sym2 W)) : DecidableRel (graphOf E).Adj := Classical.decRel _

theorem graphOf_adj {E : Finset (Sym2 W)} {u v : W} : (graphOf E).Adj u v ↔ s(u, v) ∈ E ∧ u ≠ v := by
  simp [graphOf]

theorem edgeFinset_graphOf {E : Finset (Sym2 W)} (hE : ∀ e ∈ E, ¬ e.IsDiag) :
    (graphOf E).edgeFinset = E := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeFinset, mem_edgeSet, graphOf_adj]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, fun huv => hE _ h (by rw [huv]; exact Sym2.mk_isDiag_iff.2 rfl)⟩

/-- **Approximate decompositions above the fractional threshold.** -/
theorem exists_approx_packing {δ : ℝ} (hfrac : FracThresholdLE δ) (ε η : ℝ) (hε : 0 < ε)
    (hη : 0 < η) :
    ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (part : W → Fin 3)
      (G' : Finset (Sym2 W)) (n : ℕ), n₀ ≤ n → (∀ j, #(cl part j) = n) →
      (∀ x y, s(x, y) ∈ G' → part x ≠ part y) →
      (∀ v j j', j ≠ part v → j' ≠ part v → dcl part G' v j = dcl part G' v j') →
      (∀ v j, j ≠ part v → (δ + ε) * n ≤ dcl part G' v j) →
      ∃ P : Finset (Finset W), IsTriDecomp (P.biUnion triEdges) P ∧
        P.biUnion triEdges ⊆ G' ∧ (#(G' \ P.biUnion triEdges) : ℝ) ≤ η * (n : ℝ) ^ 2 := by
  obtain ⟨n₁, h1⟩ := hfrac ε hε
  obtain ⟨n₂, h2⟩ := ATP.approx_decomposition_of_fractional (η / 9) (by positivity)
  refine ⟨max n₁ n₂, fun W _ _ part G' n hn hcl hG3 hdiv hmin => ?_⟩
  classical
  have hloop : ∀ e ∈ G', ¬ e.IsDiag := by
    intro e he hd
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      exact hG3 u u he rfl
  set Gs := graphOf G'
  have hEG : Gs.edgeFinset = G' := edgeFinset_graphOf hloop
  -- the degrees of `Gs`
  have hdeg : ∀ v (i : Fin 3), #{u | Gs.Adj v u ∧ part u = i} = dcl part G' v i := by
    intro v i
    unfold dcl cl
    congr 1
    ext u
    simp only [mem_filter, mem_univ, true_and, graphOf_adj, Gs]
    constructor
    · rintro ⟨⟨h, -⟩, hu⟩; exact ⟨hu, h⟩
    · rintro ⟨hu, h⟩
      exact ⟨⟨h, fun hvu => hG3 v u h (hvu ▸ rfl)⟩, hu⟩
  have hDD : IsDenseDivisible Gs part n (δ + ε) := by
    refine ⟨fun u v h => hG3 u v (graphOf_adj.1 h).1, fun v => ?_, fun i => ?_, fun v i hi => ?_⟩
    · unfold ABLP.degTo
      rw [hdeg, hdeg]
      exact hdiv v _ _ (by generalize part v = t; revert t; decide)
        (by generalize part v = t; revert t; decide)
    · have := hcl i
      unfold cl at this
      exact this
    · have := hmin v i hi
      rw [← hdeg v i] at this
      calc (δ + ε) * n ≤ (#{u | Gs.Adj v u ∧ part u = i} : ℝ) := this
        _ = (#{u | part u = i ∧ Gs.Adj v u} : ℝ) := by
          congr 2; ext u; simp [and_comm]
  have hcardW : Fintype.card W = 3 * n := by
    rw [← card_univ, card_eq_sum_card_fiberwise (f := part) (t := univ) fun _ _ => mem_univ _]
    simp only [Fin.sum_univ_three]
    have h0 := hcl 0; have h1' := hcl 1; have h2' := hcl 2
    unfold cl at h0 h1' h2'
    omega
  obtain ⟨w, hw⟩ := h1 W Gs part n (le_trans (le_max_left _ _) hn) hDD
  obtain ⟨P, hP, hcount⟩ := h2 W Gs (by rw [hcardW]; have := le_max_right n₁ n₂; omega)
    ⟨w, hw.1, fun e he => hw.2 e he⟩
  -- the triangles of the packing
  have htri : ∀ t ∈ P, ATP.edgesIn Gs t = triEdges t ∧ #t = 3 := by
    intro t ht
    have hcl3 := (mem_cliqueFinset_iff.1 (hP.1 ht))
    refine ⟨?_, hcl3.2⟩
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [ATP.edgesIn, mem_filter, mem_edgeFinset, mem_edgeSet, mem_triEdges,
        Sym2.mem_iff, forall_eq_or_imp, forall_eq, Sym2.mk_isDiag_iff]
      constructor
      · rintro ⟨hadj, hu, hv⟩; exact ⟨⟨hu, hv⟩, hadj.ne⟩
      · rintro ⟨⟨hu, hv⟩, huv⟩; exact ⟨hcl3.1 hu hv huv, hu, hv⟩
  have hPeq : P.biUnion (ATP.edgesIn Gs) = P.biUnion triEdges :=
    biUnion_congr rfl fun t ht => (htri t ht).1
  refine ⟨P, ⟨fun t ht => (htri t ht).2, fun s hs t ht hst => ?_, rfl⟩, ?_, ?_⟩
  · have hdisj := ATP.disjoint_edgesIn_of_packing Gs hP (mem_coe.1 hs) (mem_coe.1 ht) hst
    simp only [Function.onFun] at hdisj ⊢
    rwa [(htri s (mem_coe.1 hs)).1, (htri t (mem_coe.1 ht)).1] at hdisj
  · rw [← hPeq]
    exact (biUnion_subset.2 fun t _ => ATP.edgesIn_subset Gs t).trans hEG.le
  · rw [← hPeq]
    rw [hEG] at hcount
    refine hcount.trans (le_of_eq ?_)
    rw [hcardW]
    push_cast
    ring

end BKLOT
