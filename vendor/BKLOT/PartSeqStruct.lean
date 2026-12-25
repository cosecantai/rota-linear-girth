/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.PartitionSeqMain

/-!
# The levels of a partition sequence are partitions

If part `i` of level `q` contains its children `k i + r` (`r < k`), which are pairwise disjoint
and cover it, and level `0` is the whole vertex set, then the parts of every level are pairwise
disjoint and cover the vertex set.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem partSeq_levels {Pt : ℕ → ℕ → Finset W} {k ℓ : ℕ} (hk : 0 < k) (h0 : Pt 0 0 = univ)
    (hsub : ∀ q < ℓ, ∀ i < k ^ q, ∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i)
    (hsib : ∀ q < ℓ, ∀ i < k ^ q, ∀ r < k, ∀ r' < k, r ≠ r' →
      Disjoint (Pt (q + 1) (k * i + r)) (Pt (q + 1) (k * i + r')))
    (hcov : ∀ q < ℓ, ∀ i < k ^ q, ∀ a ∈ Pt q i, ∃ r < k, a ∈ Pt (q + 1) (k * i + r)) :
    ∀ q ≤ ℓ, (∀ i < k ^ q, ∀ i' < k ^ q, i ≠ i' → Disjoint (Pt q i) (Pt q i')) ∧
      ∀ v, ∃ i < k ^ q, v ∈ Pt q i := by
  intro q
  induction q with
  | zero =>
    intro _
    refine ⟨fun i hi i' hi' hne => ?_, fun v => ⟨0, by simp, by rw [h0]; exact mem_univ v⟩⟩
    simp only [pow_zero, Nat.lt_one_iff] at hi hi'
    exact absurd (hi.trans hi'.symm) hne
  | succ q ih =>
    intro hq
    obtain ⟨hd, hc⟩ := ih (by omega)
    have hdecomp : ∀ i < k ^ (q + 1), i / k < k ^ q ∧ i % k < k ∧ i = k * (i / k) + i % k := by
      intro i hi
      refine ⟨?_, Nat.mod_lt _ hk, (Nat.div_add_mod i k).symm⟩
      rw [Nat.div_lt_iff_lt_mul hk, ← pow_succ]
      exact hi
    refine ⟨fun i hi i' hi' hne => ?_, fun v => ?_⟩
    · obtain ⟨ha, hr, he⟩ := hdecomp i hi
      obtain ⟨ha', hr', he'⟩ := hdecomp i' hi'
      by_cases haa : i / k = i' / k
      · have hrr : i % k ≠ i' % k := fun h => hne (by rw [he, he', haa, h])
        rw [he, he', ← haa]
        exact hsib q (by omega) _ ha _ hr _ hr' hrr
      · rw [he, he']
        exact (hd _ ha _ ha' haa).mono (hsub q (by omega) _ ha _ hr) (hsub q (by omega) _ ha' _ hr')
    · obtain ⟨a, ha, hva⟩ := hc v
      obtain ⟨r, hr, hvr⟩ := hcov q (by omega) a ha v hva
      refine ⟨k * a + r, ?_, hvr⟩
      calc k * a + r < k * a + k := by omega
        _ = k * (a + 1) := by ring
        _ ≤ k * k ^ q := Nat.mul_le_mul_left _ ha
        _ = k ^ (q + 1) := by rw [pow_succ, mul_comm]

end BKLOT
