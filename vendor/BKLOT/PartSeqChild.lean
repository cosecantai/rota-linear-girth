/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.PartSeqStruct

/-!
# Densities into the children of a part

Along the partition sequence of Lemma 7.2, a vertex `v` of a part `X` of level `q` has, in each
class of each child of `X`, a density within `2k ∑_{p ≤ q} θ_p ≤ α/2` of its density in the whole
class. This also covers the children of `X` that do not contain `v`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Lemma 7.2 for tripartite graphs, with the densities into the children.** -/
theorem exists_partSeq_full (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    {n k ℓ : ℕ} (hk : 16 ≤ k) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hn : ∀ j, #(cls part univ j) = n)
    (hbig : 2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4 ≤ (n : ℝ) / k ^ ℓ) :
    ∃ Pt : ℕ → ℕ → Finset W, Pt 0 0 = univ ∧
      (∀ q ≤ ℓ, ∀ i < k ^ q, ∃ N : ℕ, (∀ j, #(cls part (Pt q i) j) = N) ∧
        (n : ℝ) / k ^ q - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2) ∧
      (∀ q ≤ ℓ, (∀ i < k ^ q, ∀ i' < k ^ q, i ≠ i' → Disjoint (Pt q i) (Pt q i')) ∧
        ∀ v, ∃ i < k ^ q, v ∈ Pt q i) ∧
      (∀ q < ℓ, ∀ i < k ^ q,
        (∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i) ∧
        (∀ r < k, ∀ r' < k, r ≠ r' → Disjoint (Pt (q + 1) (k * i + r)) (Pt (q + 1) (k * i + r'))) ∧
        (∀ a ∈ Pt q i, ∃ r < k, a ∈ Pt (q + 1) (k * i + r)) ∧
        (∀ N, (∀ j, #(cls part (Pt q i) j) = N) →
          ∀ r < k, ∀ j, #(cls part (Pt (q + 1) (k * i + r)) j) = (eqSizes N k).getD r 0) ∧
        ∀ r < k, ∀ v ∈ Pt q i, ∀ j,
          |rd G v (cls part (Pt (q + 1) (k * i + r)) j) - rd G v (cls part univ j)| ≤ α / 2) ∧
      ∀ q ≤ ℓ, ∀ i < k ^ q, ∀ v ∈ Pt q i, ∀ j,
        |rd G v (cls part (Pt q i) j) - rd G v (cls part univ j)| ≤ α / 2 := by
  have hk0 : 0 < k := by omega
  have hroom := fun q (hq : q < ℓ) N h1 h2 => room_thetaSched (N := N) hα hα1 hk hq hbig h1 h2
  obtain ⟨Pt, h0, hsize, hsplit⟩ := exists_partSeq G part (by omega : 2 ≤ k) hn
    (thetaSched α k ℓ) ℓ
    (fun q _ => ⟨thetaSched_pos hα hk0 _ _, thetaSched_le_one hα hα1 (by omega) _ _⟩) hroom
  have hθ := fun q (_ : q < ℓ) => (⟨thetaSched_pos hα hk0 ℓ q, thetaSched_le_one hα hα1
    (by omega) ℓ q⟩ : 0 < thetaSched α k ℓ q ∧ thetaSched α k ℓ q ≤ 1)
  have hrd := partSeq_rd G part (by omega : 2 ≤ k) (thetaSched α k ℓ) hθ
    (fun q hq N h1 h2 => (hroom q hq N h1 h2).1) Pt h0 hsize
    (fun q hq i hi => (hsplit q hq i hi).1) (fun q hq i hi => (hsplit q hq i hi).2.2.2.1)
    (fun q hq i hi => (hsplit q hq i hi).2.2.2.2)
  have hlev := partSeq_levels hk0 h0 (fun q hq i hi => (hsplit q hq i hi).1)
    (fun q hq i hi => (hsplit q hq i hi).2.1) (fun q hq i hi => (hsplit q hq i hi).2.2.1)
  refine ⟨Pt, h0, hsize, hlev, fun q hq i hi => ⟨(hsplit q hq i hi).1, (hsplit q hq i hi).2.1,
    (hsplit q hq i hi).2.2.1, (hsplit q hq i hi).2.2.2.1, fun r hr v hv j => ?_⟩,
    fun q hq i hi v hv j => (hrd q hq i hi v hv j).trans (sum_thetaSched hα hk0 hq)⟩
  -- one more refinement step from the parent
  obtain ⟨N, hN, hN1, hN2⟩ := hsize q hq.le i hi
  have h2k := (hroom q hq N hN1 hN2).1
  have hc := (hsplit q hq i hi).2.2.2.1 N hN r hr j
  have hcN : N / k ≤ (eqSizes N k).getD r 0 := by
    rcases getD_eqSizes_mem (N := N) hk0 hr with h | h <;> rw [h]
    exact Nat.le_succ _
  have hNc : N ≤ 2 * k * (eqSizes N k).getD r 0 := by
    have h1 := Nat.div_add_mod N k
    have h2 := Nat.mod_lt N hk0
    have h3 : k * (N / k) ≤ k * (eqSizes N k).getD r 0 := Nat.mul_le_mul_left _ hcN
    nlinarith
  have hstep := ratio_step (dc := (#((cls part (Pt (q + 1) (k * i + r)) j).filter (G.Adj v)) : ℝ))
    (dX := (#((cls part (Pt q i) j).filter (G.Adj v)) : ℝ))
    (c := (#(cls part (Pt (q + 1) (k * i + r)) j) : ℝ)) (N := (#(cls part (Pt q i) j) : ℝ))
    (k := (k : ℝ)) (θ := thetaSched α k ℓ q)
    (by rw [hc]; exact_mod_cast (Nat.div_pos (by omega) hk0).trans_le hcN)
    (by rw [hN j]; exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hk0)
    (by rw [hc, hN j]; exact_mod_cast hNc) ((hsplit q hq i hi).2.2.2.2 r hr j v hv)
    (hθ q hq).1.le
  have hpar := hrd q hq.le i hi v hv j
  have hsum := sum_thetaSched hα hk0 (q := q + 1) (ℓ := ℓ) (by omega)
  rw [sum_range_succ, mul_add] at hsum
  unfold rd at hpar ⊢
  calc _ ≤ |(#((cls part (Pt (q + 1) (k * i + r)) j).filter (G.Adj v)) : ℝ) /
          #(cls part (Pt (q + 1) (k * i + r)) j) -
          (#((cls part (Pt q i) j).filter (G.Adj v)) : ℝ) / #(cls part (Pt q i) j)| +
        |(#((cls part (Pt q i) j).filter (G.Adj v)) : ℝ) / #(cls part (Pt q i) j) -
          (#((cls part univ j).filter (G.Adj v)) : ℝ) / #(cls part univ j)| := abs_sub_le _ _ _
    _ ≤ 2 * k * thetaSched α k ℓ q + 2 * k * ∑ p ∈ range q, thetaSched α k ℓ p :=
        add_le_add hstep hpar
    _ ≤ α / 2 := by linarith

end BKLOT
