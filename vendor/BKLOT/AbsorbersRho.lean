/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma66

/-!
# Lemma 6.6 of BKLOT with a local count of the graphs to absorb

The same as `exists_absorbers`, but the maximum degree of the absorbers is bounded in terms of the
largest number `ρ` of graphs `Hᵢ` through a single vertex, instead of their total number `m`. This
is what the edge balancing graph needs, where `m` is of order `n²` but every vertex lies in few of
the `Hᵢ`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Lemma 6.6 for triangles**, with the degree bound in terms of the number `ρ` of the `Hᵢ`
through a vertex. -/
theorem exists_absorbers_rho (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    {n s m k θ ρ : ℕ} (w₀ : W)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hnon : ∀ x (i : Fin 3), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G.Adj x w) ≤ s)
    (H : ℕ → Finset (Sym2 W))
    (hloop : ∀ i < m, ∀ e ∈ H i, ¬ e.IsDiag)
    (hcross : ∀ i < m, ∀ x y, s(x, y) ∈ H i → part x ≠ part y)
    (hdiv : ∀ i < m, ∀ x ∈ vset (H i),
      #((vset (H i)).filter fun y => s(x, y) ∈ H i ∧ part y = part x + 1) =
        #((vset (H i)).filter fun y => s(x, y) ∈ H i ∧ part y = part x + 2))
    (hk : ∀ i < m, #(vset (H i)) ≤ k) (hθ : 0 < θ)
    (hρ : ∀ x, #((range m).filter fun i => x ∈ vset (H i)) ≤ ρ)
    (hroom : 4 * (θ + absBound k (k ^ 2) + ρ * absBound k (k ^ 2)) +
      2 * m * absBound k (k ^ 2) ^ 2 / θ + absBound k (k ^ 2) < n - 4 * s - 4 - k) :
    ∃ A : ℕ → Finset (Sym2 W),
      (∀ i < m, A i ⊆ G.edgeFinset) ∧ (∀ i < m, Disjoint (A i) (H i)) ∧
      (∀ i < m, HasTriDecomp (A i)) ∧ (∀ i < m, HasTriDecomp (A i ∪ H i)) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ x, edeg ((range m).biUnion A) x ≤ θ + absBound k (k ^ 2) + ρ * absBound k (k ^ 2) := by
  classical
  have hJ : ∀ i < m, (relabel (H i) w₀ part).Valid := fun i hi =>
    relabel_valid (hloop i hi) (hcross i hi) (hdiv i hi)
  have hex : ∀ i, ∃ idx : Sym2 ℕ → ℕ, i < m →
      (relabel (H i) w₀ part).JH.MValid (relabel (H i) w₀ part).MA idx := by
    intro i
    by_cases hi : i < m
    · obtain ⟨idx, hM⟩ := EInput.exists_JH_idx (hJ i hi)
      exact ⟨idx, fun _ => hM⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose idx hM using hex
  let g : ℕ → Gadget W := fun i =>
    ⟨(relabel (H i) w₀ part).absorber (idx i), #(vset (H i)), dec (H i) w₀,
      fun v => (univ.filter fun w => part w = (relabel (H i) w₀ part).clsA (idx i) v) \
        (range #(vset (H i))).image (dec (H i) w₀)⟩
  have hX : ∀ i < m, #((range #(vset (H i))).image (dec (H i) w₀)) ≤ k := fun i hi =>
    card_image_le.trans ((card_range _).le.trans (hk i hi))
  have hB : ∀ i < m, #(supp (g i).A) ≤ absBound k (k ^ 2) := by
    intro i hi
    have hsupp : #(supp (relabel (H i) w₀ part).G) ≤ k := by
      rw [supp_relabel]
      exact card_image_le.trans (hk i hi)
    exact (EInput.card_supp_absorber (hJ i hi) (hM i hi)).trans (absBound_mono (hk i hi)
      ((EInput.hA_le _).trans ((card_le_supp_sq _).trans (Nat.pow_le_pow_left hsupp 2))))
  -- the roots of the `i`-th gadget are vertices of `Hᵢ`
  have hroot : ∀ x, rootCount g m x ≤ ρ := by
    intro x
    refine (card_le_card fun i hi => ?_).trans (hρ x)
    obtain ⟨hi, hx⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨hi, ?_⟩
    obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
    exact dec_mem w₀ (mem_filter.1 hv).2
  obtain ⟨f, hemb, hdisj, hdeg⟩ := exists_many_embeddings (augG G part) (d := 4)
    (B := absBound k (k ^ 2)) (ρ := ρ) (m := m) hθ g
    (fun i hi => EInput.natDegen_absorber (hJ i hi) (hM i hi))
    (fun i hi e he => EInput.absorber_loopless (hJ i hi) (hM i hi) he)
    (fun i hi => EInput.touches_absorber (hJ i hi) (hM i hi))
    (fun i hi u _ v _ hu hv h => dec_inj w₀ hu hv h) hB hroot
    (fun i hi v _ _ S hS => hroom.trans_le ((Nat.sub_le_sub_left (hX i hi) _).trans
      (card_common_aug G part hpart hnon S _ hS _)))
  have emb : ∀ i < m, _ := fun i hi =>
    embedded_absorber (G := G) (hJ i hi) (hM i hi) (r := dec (H i) w₀) (f := f i)
      (fun u hu v hv h => dec_inj w₀ hu hv h) (fun u _ => rfl) (hemb i hi).1 (hemb i hi).2.1
      (hemb i hi).2.2.1 (hemb i hi).2.2.2
  refine ⟨fun i => (g i).A.image (Sym2.map (f i)), fun i hi => (emb i hi).1, fun i hi => ?_,
    fun i hi => (emb i hi).2.2.1, fun i hi => ?_, hdisj, hdeg⟩
  · have := (emb i hi).2.1
    rwa [image_relabel] at this
  · have := (emb i hi).2.2.2
    rwa [image_relabel] at this

end BKLOT
