/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Cor75
public import BKLOT.Lemma111On

/-!
# The partition sequence seen from one part

Structural facts about the partition sequences of `BKLOT.Cor75Hyp`: the children of a part cover
it and are pairwise disjoint, their classes have `⌊N/k⌋` or `⌊N/k⌋ + 1` vertices, and an edge of
the reserve `R_{q+1}` lies inside a part of level `q`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W] {part : W → Fin 3} {G : SimpleGraph W}
  [DecidableRel G.Adj] {n k ℓ : ℕ} {α ε ρ γ : ℝ} {Pt : ℕ → ℕ → Finset W}
  {R : ℕ → Finset (Sym2 W)}

section

variable (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε) (ρ := ρ) (γ := γ) Pt R)
include h

theorem Cor75Hyp.k_pos : 0 < k := by have := h.hk; omega

theorem Cor75Hyp.part_unique {q : ℕ} (hq : q ≤ ℓ) {i i' : ℕ} (hi : i < k ^ q) (hi' : i' < k ^ q)
    {v : W} (hv : v ∈ Pt q i) (hv' : v ∈ Pt q i') : i = i' := by
  by_contra hne
  exact disjoint_left.1 ((h.hlev q hq).1 i hi i' hi' hne) hv hv'

theorem Cor75Hyp.child_cover {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {v : W}
    (hv : v ∈ Pt q i) : ∃ r < k, v ∈ Pt (q + 1) (k * i + r) := by
  have hk0 := h.k_pos
  obtain ⟨i', hi', hvi'⟩ := (h.hlev (q + 1) hq).2 v
  have ha : i' / k < k ^ q := by
    rw [Nat.div_lt_iff_lt_mul hk0]
    calc i' < k ^ (q + 1) := hi'
      _ = k ^ q * k := pow_succ k q
  have hsub := h.hsub q hq (i' / k) ha (i' % k) (Nat.mod_lt _ hk0)
  rw [Nat.div_add_mod] at hsub
  have := h.part_unique hq.le ha hi (hsub hvi') hv
  refine ⟨i' % k, Nat.mod_lt _ hk0, ?_⟩
  rw [← this, Nat.div_add_mod]
  exact hvi'

theorem Cor75Hyp.child_disj {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {r r' : ℕ} (hr : r < k)
    (hr' : r' < k) (hrr : r ≠ r') :
    Disjoint (Pt (q + 1) (k * i + r)) (Pt (q + 1) (k * i + r')) :=
  (h.hlev (q + 1) hq).1 _ (h.child_lt hi hr) _ (h.child_lt hi hr') (by omega)

theorem Cor75Hyp.child_sub {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {r : ℕ} (hr : r < k) :
    Pt (q + 1) (k * i + r) ⊆ Pt q i := h.hsub q hq i hi r hr

theorem Cor75Hyp.child_size {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {N : ℕ}
    (hN : ∀ j, #(cls part (Pt q i) j) = N) {r : ℕ} (hr : r < k) (j : Fin 3) :
    N / k ≤ #(cls part (Pt (q + 1) (k * i + r)) j) ∧
      #(cls part (Pt (q + 1) (k * i + r)) j) ≤ N / k + 1 := by
  rw [h.hsz q hq i hi N hN r hr j]
  rcases getD_eqSizes_mem (N := N) h.k_pos hr with h' | h' <;> rw [h'] <;> omega

theorem Cor75Hyp.child_size_eq {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {N : ℕ}
    (hN : ∀ j, #(cls part (Pt q i) j) = N) {r : ℕ} (hr : r < k) (j j' : Fin 3) :
    #(cls part (Pt (q + 1) (k * i + r)) j) = #(cls part (Pt (q + 1) (k * i + r)) j') := by
  rw [h.hsz q hq i hi N hN r hr j, h.hsz q hq i hi N hN r hr j']

/-- An edge of `R_{q+1}` lies inside a part of level `q` and crosses the parts of level `q+1`. -/
theorem Cor75Hyp.R_spec {q : ℕ} (hq : q < ℓ) {e : Sym2 W} (he : e ∈ R (q + 1)) :
    e ∈ crossE Pt k (q + 1) G.edgeFinset ∧ ∃ i < k ^ q, ∀ v ∈ e, v ∈ Pt q i := by
  have := (h.hR (q + 1) (by omega) (by omega)).1 e he
  simpa using this

/-- Inside a part `Pt q i`, the parts `Pt (q+1) (k i + r)` are exactly the parts of level `q+1`
meeting it. -/
theorem Cor75Hyp.child_of_meet {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {i' : ℕ}
    (hi' : i' < k ^ (q + 1)) {v : W} (hv : v ∈ Pt q i) (hv' : v ∈ Pt (q + 1) i') :
    ∃ r < k, i' = k * i + r := by
  obtain ⟨r, hr, hvr⟩ := h.child_cover hq hi hv
  exact ⟨r, hr, h.part_unique hq hi' (h.child_lt hi hr) hv' hvr⟩

end

end BKLOT
