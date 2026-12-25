/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ThetaHost
public import BKLOT.Lemma66

/-!
# Many edge-disjoint copies of `θ` in the host (Lemma 5.2 of BKLOT applied to `θ(K(N))`)

The copies of `θ` have no roots: every vertex is placed in the cell of its label. Since `θ` has
back-degeneracy `2`, the greedy embedding of Lemma 5.2 (`exists_many_embeddings`) only needs every
set of at most two vertices to have many common neighbours in every cell. As in Lemma 6.6, the
embedding is run in the graph augmented by all pairs inside a class, where a vertex misses at most
`σ + 1` vertices of every cell; every embedded edge joins two classes and so lies in `G`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Common neighbourhoods inside a set of one class, in the augmented graph. -/
theorem card_common_aug_cell (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    {T : Finset W} {j : Fin 3} (hT : ∀ w ∈ T, part w = j) {σ : ℕ}
    (hσ : ∀ x, part x ≠ j → #(T.filter fun w => ¬ G.Adj x w) ≤ σ) (S : Finset W) :
    #T ≤ #(commonNbrs (augG G part) S ∩ T) + #S * (σ + 1) := by
  classical
  have hsub : T ⊆ (commonNbrs (augG G part) S ∩ T) ∪
      S.biUnion fun x => T.filter fun w => ¬ (augG G part).Adj x w := by
    intro w hw
    by_cases h : ∀ x ∈ S, (augG G part).Adj x w
    · exact mem_union_left _ (mem_inter.2 ⟨by simpa [commonNbrs] using h, hw⟩)
    · push Not at h
      obtain ⟨x, hx, hxw⟩ := h
      exact mem_union_right _ (mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hw, hxw⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  calc ∑ x ∈ S, #(T.filter fun w => ¬ (augG G part).Adj x w) ≤ ∑ _x ∈ S, (σ + 1) := by
        refine sum_le_sum fun x _ => ?_
        by_cases hx : part x = j
        · refine (card_le_card (s := T.filter fun w => ¬ (augG G part).Adj x w)
            (t := {x}) fun w hw => ?_).trans (by simp)
          obtain ⟨hwT, hw⟩ := mem_filter.1 hw
          rw [mem_singleton]
          by_contra hne
          exact hw (Or.inr ⟨Ne.symm hne, hx.trans (hT w hwT).symm⟩)
        · refine (card_le_card fun w hw => ?_).trans ((hσ x hx).trans (Nat.le_succ σ))
          obtain ⟨hwT, hw⟩ := mem_filter.1 hw
          exact mem_filter.2 ⟨hwT, fun h => hw (Or.inl h)⟩
    _ = #S * (σ + 1) := by rw [sum_const, smul_eq_mul]

namespace Theta

variable {k : ℕ}

/-- Adjacent vertices of `θ` have labels in different classes. -/
theorem cross_Th {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ok S) {a b : ℕ}
    (h : s(a, b) ∈ Th S) :
    ∃ va vb : KVert k, glab (k := k) a = some va ∧ glab (k := k) b = some vb ∧ va.2 ≠ vb.2 := by
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 h
  obtain ⟨u, v, huv, hz⟩ := mem_blk.1 hz
  have hc := tmpl_cross _ _ _ (hS p hp) u v huv
  rcases Sym2.eq_iff.1 hz with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨_, _, glab_loc _ _ _, glab_loc _ _ _, hc⟩
  · exact ⟨_, _, glab_loc _ _ _, glab_loc _ _ _, Ne.symm hc⟩

/-- The cells of the labels, as gadget labels. -/
noncomputable def cellL (part : W → Fin 3) (P : ℕ → Finset W) (x : ℕ) : Finset W :=
  (glab (k := k) x).elim ∅ (cell part P)

/-- **Lemma 5.2 for `θ`**: `ℓ` edge-disjoint copies of `θ` (the blocks `S₀`) in `G`, compatible
with the labels, with maximum degree at most `θ + B`. -/
theorem exists_theta_copies (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    (P : ℕ → Finset W) {S₀ : Finset ((KVert k × KVert k) × ℕ)} (hS₀ : Ok S₀)
    {ℓ θ B σ c₀ : ℕ} (hθ : 0 < θ) (w₀ : W) (hB : #(supp (Th S₀)) ≤ B)
    (hσ : ∀ x (v : KVert k), part x ≠ v.2 → #((cell part P v).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hc₀ : ∀ v : KVert k, c₀ ≤ #(cell part P v))
    (hroom : 2 * (θ + B + 0 * B) + 2 * ℓ * B ^ 2 / θ + B < c₀ - 2 * (σ + 1)) :
    ∃ f : ℕ → ℕ → W, (∀ s < ℓ, IsEmb part P S₀ (f s)) ∧
      (∀ s < ℓ, (Th S₀).image (Sym2.map (f s)) ⊆ G.edgeFinset) ∧
      (∀ s < ℓ, ∀ s' < ℓ, s ≠ s' → Disjoint ((Th S₀).image (Sym2.map (f s)))
        ((Th S₀).image (Sym2.map (f s')))) ∧
      ∀ x, edeg ((range ℓ).biUnion fun s => (Th S₀).image (Sym2.map (f s))) x ≤ θ + B + 0 * B := by
  classical
  let g : ℕ → Gadget W := fun _ => ⟨Th S₀, 0, fun _ => w₀, cellL (k := k) part P⟩
  have hroot : ∀ x, rootCount g ℓ x ≤ 0 := by
    intro x
    refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun i _ hx => ?_)).le
    obtain ⟨v, hv, -⟩ := mem_image.1 hx
    exact absurd (mem_filter.1 hv).2 (Nat.not_lt_zero _)
  have hL : ∀ x ∈ supp (Th S₀), ∀ v, glab (k := k) x = some v →
      cellL (k := k) part P x = cell part P v := by
    intro x _ v hv
    simp [cellL, hv]
  obtain ⟨f, hemb, hdisj, hdeg⟩ := exists_many_embeddings (augG G part) (d := 2) (B := B)
    (ρ := 0) (m := ℓ) hθ g (fun _ _ => natDegen_Th hS₀) (fun _ _ => loopless_Th hS₀)
    (fun _ _ => touches_Th S₀) (fun _ _ u _ _ _ hu => absurd hu (Nat.not_lt_zero _))
    (fun _ _ => hB) hroot (by
      intro i _ v hv _ S hS
      obtain ⟨u, hu⟩ := glab_some hv
      show _ < #(commonNbrs (augG G part) S ∩ cellL (k := k) part P v)
      rw [hL v hv u hu]
      have hT : ∀ w ∈ cell part P u, part w = u.2 := fun w hw => part_of_mem_cls hw
      have h1 := card_common_aug_cell G part hT (fun x hx => hσ x u hx) S
      have h2 := hc₀ u
      have h3 : #S * (σ + 1) ≤ 2 * (σ + 1) := Nat.mul_le_mul_right _ hS
      omega)
  refine ⟨f, fun s hs => ⟨(hemb s hs).2.2.1, fun x hx v hv => ?_⟩, fun s hs => ?_, hdisj, hdeg⟩
  · have := (hemb s hs).2.1 x hx (Nat.zero_le _)
    rwa [show (g s).L x = cell part P v from hL x hx v hv] at this
  · intro z hz
    obtain ⟨e, he, rfl⟩ := mem_image.1 hz
    have hadj := (hemb s hs).2.2.2 e he
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨va, vb, ha, hb, hne⟩ := cross_Th hS₀ he
      have hsa : a ∈ supp (Th S₀) := mem_supp.2 ⟨_, he, Sym2.mem_mk_left _ _⟩
      have hsb : b ∈ supp (Th S₀) := mem_supp.2 ⟨_, he, Sym2.mem_mk_right _ _⟩
      have hfa : f s a ∈ cell part P va := by
        have := (hemb s hs).2.1 a hsa (Nat.zero_le _)
        rwa [show (g s).L a = cell part P va from hL a hsa va ha] at this
      have hfb : f s b ∈ cell part P vb := by
        have := (hemb s hs).2.1 b hsb (Nat.zero_le _)
        rwa [show (g s).L b = cell part P vb from hL b hsb vb hb] at this
      rw [Sym2.map_mk] at hadj ⊢
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hadj ⊢
      rcases hadj with h | ⟨-, h⟩
      · exact h
      · exact absurd ((part_of_mem_cls hfa).symm.trans (h.trans (part_of_mem_cls hfb))) hne

end Theta

end BKLOT
