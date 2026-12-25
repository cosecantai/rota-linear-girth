/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.PartitionSeq

/-!
# Densities along a partition sequence

Along the partition sequence of `BKLOT.exists_partSeq`, the density `d(v, X_j)/|X_j|` of a vertex
`v` into class `j` of a part `X` containing it moves by at most `2kθ_p` at each level `p`. So it
stays within `2k ∑_{p<q} θ_p` of its density `d(v, V_j)/n` in the whole graph. This gives the
minimum degree condition (Pa4) and, for a `K₃`-divisible graph, the balance condition (S3) of a
partition sequence.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The density of `v` into `S`. -/
noncomputable def rd (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) (S : Finset W) : ℝ :=
  (#(S.filter (G.Adj v)) : ℝ) / #S

/-- One level of refinement moves a density by at most `2kθ`. -/
theorem ratio_step {dc dX c N k θ : ℝ} (hc : 0 < c) (hN : 0 < N) (hk : 0 < k)
    (hcN : N ≤ 2 * k * c) (h : |dc - dX * c / N| ≤ θ * N) (hθ : 0 ≤ θ) :
    |dc / c - dX / N| ≤ 2 * k * θ := by
  have e : dc / c - dX / N = (dc - dX * c / N) / c := by field_simp
  rw [e, abs_div, abs_of_pos hc, div_le_iff₀ hc]
  calc |dc - dX * c / N| ≤ θ * N := h
    _ ≤ θ * (2 * k * c) := mul_le_mul_of_nonneg_left hcN hθ
    _ = 2 * k * θ * c := by ring

/-- **Densities along a partition sequence.** -/
theorem partSeq_rd (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    {n k ℓ : ℕ} (hk : 2 ≤ k) (θ : ℕ → ℝ) (hθ : ∀ q < ℓ, 0 < θ q ∧ θ q ≤ 1)
    (hroom : ∀ q < ℓ, ∀ N : ℕ, (n : ℝ) / k ^ q - 2 ≤ N → (N : ℝ) ≤ n / k ^ q + 2 → 2 * k ≤ N)
    (Pt : ℕ → ℕ → Finset W) (h0 : Pt 0 0 = univ)
    (hsize : ∀ q ≤ ℓ, ∀ i < k ^ q, ∃ N : ℕ, (∀ j, #(cls part (Pt q i) j) = N) ∧
      (n : ℝ) / k ^ q - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2)
    (hsub : ∀ q < ℓ, ∀ i < k ^ q, ∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i)
    (hsz : ∀ q < ℓ, ∀ i < k ^ q, ∀ N, (∀ j, #(cls part (Pt q i) j) = N) →
      ∀ r < k, ∀ j, #(cls part (Pt (q + 1) (k * i + r)) j) = (eqSizes N k).getD r 0)
    (hdeg : ∀ q < ℓ, ∀ i < k ^ q, ∀ r < k, ∀ j, ∀ v ∈ Pt q i,
      |(#((cls part (Pt (q + 1) (k * i + r)) j).filter (G.Adj v)) : ℝ) -
        #((cls part (Pt q i) j).filter (G.Adj v)) * #(cls part (Pt (q + 1) (k * i + r)) j) /
          #(cls part (Pt q i) j)| ≤ θ q * #(cls part (Pt q i) j)) :
    ∀ q ≤ ℓ, ∀ i < k ^ q, ∀ v ∈ Pt q i, ∀ j,
      |rd G v (cls part (Pt q i) j) - rd G v (cls part univ j)| ≤
        2 * k * ∑ p ∈ range q, θ p := by
  have hk0 : 0 < k := by omega
  intro q
  induction q with
  | zero =>
    intro _ i hi v _ j
    obtain rfl : i = 0 := by simpa using hi
    simp [h0]
  | succ q ih =>
    intro hq i hi v hv j
    obtain ⟨a, r, hr, rfl⟩ : ∃ a r, r < k ∧ i = k * a + r :=
      ⟨i / k, i % k, Nat.mod_lt _ hk0, (Nat.div_add_mod i k).symm⟩
    have ha : a < k ^ q := by
      have : k * a < k * k ^ q := by
        calc k * a ≤ k * a + r := Nat.le_add_right _ _
          _ < k ^ (q + 1) := hi
          _ = k * k ^ q := by rw [pow_succ, mul_comm]
      exact Nat.lt_of_mul_lt_mul_left this
    have hva : v ∈ Pt q a := hsub q (by omega) a ha r hr hv
    have hIH := ih (by omega) a ha v hva j
    obtain ⟨N, hN, hN1, hN2⟩ := hsize q (by omega) a ha
    have h2k := hroom q (by omega) N hN1 hN2
    have hc := hsz q (by omega) a ha N hN r hr j
    have hcN : N / k ≤ (eqSizes N k).getD r 0 := by
      rcases getD_eqSizes_mem (N := N) hk0 hr with h | h <;> rw [h]
      exact Nat.le_succ _
    have hNc : N ≤ 2 * k * (eqSizes N k).getD r 0 := by
      have h1 := Nat.div_add_mod N k
      have h2 := Nat.mod_lt N hk0
      have h3 : k * (N / k) ≤ k * (eqSizes N k).getD r 0 := Nat.mul_le_mul_left _ hcN
      nlinarith
    have hstep := ratio_step (dc := (#((cls part (Pt (q + 1) (k * a + r)) j).filter (G.Adj v)) : ℝ))
      (dX := (#((cls part (Pt q a) j).filter (G.Adj v)) : ℝ))
      (c := (#(cls part (Pt (q + 1) (k * a + r)) j) : ℝ)) (N := (#(cls part (Pt q a) j) : ℝ))
      (k := (k : ℝ)) (θ := θ q)
      (by rw [hc]; exact_mod_cast (Nat.div_pos (by omega) hk0).trans_le hcN)
      (by rw [hN j]; exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hk0)
      (by rw [hc, hN j]; exact_mod_cast hNc) (hdeg q (by omega) a ha r hr j v hva)
      (hθ q (by omega)).1.le
    rw [Finset.sum_range_succ, mul_add]
    unfold rd at hIH ⊢
    calc _ ≤ |(#((cls part (Pt (q + 1) (k * a + r)) j).filter (G.Adj v)) : ℝ) /
            #(cls part (Pt (q + 1) (k * a + r)) j) -
            (#((cls part (Pt q a) j).filter (G.Adj v)) : ℝ) / #(cls part (Pt q a) j)| +
          |(#((cls part (Pt q a) j).filter (G.Adj v)) : ℝ) / #(cls part (Pt q a) j) -
            (#((cls part univ j).filter (G.Adj v)) : ℝ) / #(cls part univ j)| := abs_sub_le _ _ _
      _ ≤ 2 * k * θ q + 2 * k * ∑ p ∈ range q, θ p := add_le_add hstep hIH
      _ = _ := by ring

end BKLOT
