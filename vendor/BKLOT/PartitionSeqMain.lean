/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.PartitionSeqDeg

/-!
# Lemma 7.2 of BKLOT for tripartite graphs: partition sequences

With the schedule `θ_q = α/(4k) · 2^{-(ℓ-q)}` the errors of the levels add up to at most `α/2`,
and the size conditions of every level hold as soon as `k ≥ 16` and the bottom parts are large:
`n/k^ℓ ≥ 2^25 k^6/α^4`. So the vertex set of a tripartite graph with `n` vertices in each class
has a partition sequence of `ℓ` levels in which every part `X` of level `q` has the same number
`N` of vertices in each class, `|N - n/k^q| ≤ 2`, and the density of every vertex `v ∈ X` into each
class of `X` is within `α` of its density into the whole class.
-/

@[expose] public section

open Finset

namespace BKLOT

/-- The schedule of errors. -/
noncomputable def thetaSched (α : ℝ) (k ℓ q : ℕ) : ℝ := α / (4 * k) * (1 / 2) ^ (ℓ - q)

theorem thetaSched_pos {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 0 < k) (ℓ q : ℕ) :
    0 < thetaSched α k ℓ q := by
  unfold thetaSched
  have : (0 : ℝ) < k := by exact_mod_cast hk
  positivity

theorem thetaSched_le_one {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {k : ℕ} (hk : 1 ≤ k) (ℓ q : ℕ) :
    thetaSched α k ℓ q ≤ 1 := by
  unfold thetaSched
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : α / (4 * k) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
  have h2 : ((1 : ℝ) / 2) ^ (ℓ - q) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  calc α / (4 * k) * (1 / 2) ^ (ℓ - q) ≤ 1 * 1 :=
        mul_le_mul h1 h2 (by positivity) (by norm_num)
    _ = 1 := by norm_num

/-- The errors add up to at most `α / 2`. -/
theorem sum_thetaSched {α : ℝ} (hα : 0 < α) {k : ℕ} (hk : 0 < k) {ℓ q : ℕ} (hq : q ≤ ℓ) :
    2 * k * ∑ p ∈ range q, thetaSched α k ℓ p ≤ α / 2 := by
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have hgeo : ∑ p ∈ range q, ((1 : ℝ) / 2) ^ (ℓ - p) ≤ 1 := by
    -- the terms are distinct powers `2^{-(ℓ-p)}` with `ℓ - p ≥ 1`
    have h : ∀ q, q ≤ ℓ → ∑ p ∈ range q, ((1 : ℝ) / 2) ^ (ℓ - p) = (1 / 2) ^ (ℓ - q) - (1 / 2) ^ ℓ := by
      intro q
      induction q with
      | zero => intro _; simp
      | succ q ih =>
        intro hq
        rw [sum_range_succ, ih (by omega)]
        have : ℓ - q = (ℓ - (q + 1)) + 1 := by omega
        rw [this, pow_succ]
        ring
    rw [h q hq]
    have : ((1 : ℝ) / 2) ^ (ℓ - q) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have : (0 : ℝ) ≤ (1 / 2) ^ ℓ := by positivity
    linarith
  unfold thetaSched
  rw [← mul_sum]
  calc 2 * (k : ℝ) * (α / (4 * k) * ∑ p ∈ range q, (1 / 2) ^ (ℓ - p))
      = α / 2 * ∑ p ∈ range q, ((1 : ℝ) / 2) ^ (ℓ - p) := by field_simp; ring
    _ ≤ α / 2 * 1 := mul_le_mul_of_nonneg_left hgeo (by positivity)
    _ = α / 2 := mul_one _

/-- The size conditions of a level hold for the schedule when the bottom parts are large. -/
theorem room_thetaSched {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1) {n k ℓ q N : ℕ} (hk : 16 ≤ k)
    (hq : q < ℓ) (hbig : 2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4 ≤ (n : ℝ) / k ^ ℓ)
    (hN1 : (n : ℝ) / k ^ q - 2 ≤ N) (hN2 : (N : ℝ) ≤ n / k ^ q + 2) :
    2 * k ≤ N ∧
      2 * ((3 * N * 2 : ℕ) : ℝ) < (thetaSched α k ℓ q ^ 2 * ((N / k : ℕ) : ℝ) / 32) ^ 2 := by
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  obtain ⟨d, rfl⟩ : ∃ d, ℓ = q + (d + 1) := ⟨ℓ - q - 1, by omega⟩
  set x : ℝ := (n : ℝ) / k ^ q with hx
  -- `x ≥ M k^{d+1}` and `k^{d+1} ≥ 16^{d+1}`
  have hxM : 2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4 * (k : ℝ) ^ (d + 1) ≤ x := by
    have e : x = (n : ℝ) / k ^ (q + (d + 1)) * (k : ℝ) ^ (d + 1) := by
      rw [hx, pow_add]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right hbig (by positivity)
  have h16 : (16 : ℝ) ^ (d + 1) ≤ (k : ℝ) ^ (d + 1) := pow_le_pow_left₀ (by norm_num) hkR _
  have hM16 : (2 : ℝ) ^ 25 * (k : ℝ) ^ 6 / α ^ 4 * 16 ^ (d + 1) ≤ x :=
    le_trans (mul_le_mul_of_nonneg_left h16 (by positivity)) hxM
  have hθ4 : thetaSched α k (q + (d + 1)) q ^ 4 * 16 ^ (d + 1) = (α / (4 * k)) ^ 4 := by
    unfold thetaSched
    rw [show q + (d + 1) - q = d + 1 by omega, mul_pow, ← pow_mul, mul_assoc]
    have e : ((1 : ℝ) / 2) ^ ((d + 1) * 4) * 16 ^ (d + 1) = 1 := by
      rw [mul_comm (d + 1) 4, pow_mul, ← mul_pow]
      norm_num
    rw [e, mul_one]
  -- `θ⁴ x ≥ 2^17 k²`
  have hθx : 2 ^ 17 * (k : ℝ) ^ 2 ≤ thetaSched α k (q + (d + 1)) q ^ 4 * x := by
    have h1 := mul_le_mul_of_nonneg_left hM16
      (by positivity : (0 : ℝ) ≤ thetaSched α k (q + (d + 1)) q ^ 4)
    have h2 : thetaSched α k (q + (d + 1)) q ^ 4 * (2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4 * 16 ^ (d + 1)) =
        2 ^ 17 * (k : ℝ) ^ 2 := by
      rw [show thetaSched α k (q + (d + 1)) q ^ 4 * (2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4 * 16 ^ (d + 1)) =
        (thetaSched α k (q + (d + 1)) q ^ 4 * 16 ^ (d + 1)) * (2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4) by ring,
        hθ4]
      field_simp
      ring
    linarith
  -- `x` is large
  have hxbig : 2 ^ 25 * (k : ℝ) ^ 6 ≤ x := by
    have h1 : (2 : ℝ) ^ 25 * (k : ℝ) ^ 6 ≤ 2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4 := by
      rw [le_div_iff₀ (by positivity)]
      have : α ^ 4 ≤ 1 := pow_le_one₀ hα.le hα1
      nlinarith [pow_pos hk0 6]
    have h2 : (1 : ℝ) ≤ 16 ^ (d + 1) := one_le_pow₀ (by norm_num)
    nlinarith [hM16, h1, h2, pow_pos hk0 6]
  have hk6 : 16 * (k : ℝ) ≤ (k : ℝ) ^ 6 := by
    have h5 : (16 : ℝ) ≤ k ^ 5 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hkR 5)
    calc 16 * (k : ℝ) ≤ k ^ 5 * k := by nlinarith
      _ = k ^ 6 := by ring
  have hxk : 8 * (k : ℝ) + 8 ≤ x := by nlinarith
  have hNR : (2 : ℝ) * k ≤ N := by linarith
  refine ⟨by exact_mod_cast hNR, ?_⟩
  -- `⌊N/k⌋ ≥ x/(2k)` and `N ≤ 2x`
  have hfl : x / (2 * k) ≤ ((N / k : ℕ) : ℝ) := by
    have := Nat.lt_mul_div_succ N (by omega : 0 < k)
    have h : (N : ℝ) < k * ((N / k : ℕ) + 1) := by exact_mod_cast this
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hN2x : (N : ℝ) ≤ 2 * x := by linarith
  set θ := thetaSched α k (q + (d + 1)) q
  have hθ0 : 0 < θ := thetaSched_pos hα (by omega) _ _
  have hx0 : 0 < x := by linarith
  have hfl0 : 0 ≤ x / (2 * k) := by positivity
  have key : (θ ^ 2 * (x / (2 * k)) / 32) ^ 2 ≤ (θ ^ 2 * ((N / k : ℕ) : ℝ) / 32) ^ 2 := by
    gcongr
  refine lt_of_lt_of_le ?_ key
  push_cast
  have e : (θ ^ 2 * (x / (2 * k)) / 32) ^ 2 = θ ^ 4 * x * x / (4096 * k ^ 2) := by
    field_simp
    ring
  rw [e, lt_div_iff₀ (by positivity)]
  have : 2 * (3 * (N : ℝ) * 2) * (4096 * k ^ 2) ≤ 24 * x * (4096 * k ^ 2) := by
    have : (0 : ℝ) ≤ 4096 * k ^ 2 := by positivity
    nlinarith
  have h2 : 24 * x * (4096 * k ^ 2) < 2 ^ 17 * k ^ 2 * x := by nlinarith [pow_pos hk0 2]
  have h3 : 2 ^ 17 * (k : ℝ) ^ 2 * x ≤ θ ^ 4 * x * x := by nlinarith
  linarith

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Lemma 7.2 for tripartite graphs.** -/
theorem exists_partSeq_main (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    {n k ℓ : ℕ} (hk : 16 ≤ k) {α : ℝ} (hα : 0 < α) (hα1 : α ≤ 1)
    (hn : ∀ j, #(cls part univ j) = n)
    (hbig : 2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4 ≤ (n : ℝ) / k ^ ℓ) :
    ∃ Pt : ℕ → ℕ → Finset W, Pt 0 0 = univ ∧
      (∀ q ≤ ℓ, ∀ i < k ^ q, ∃ N : ℕ, (∀ j, #(cls part (Pt q i) j) = N) ∧
        (n : ℝ) / k ^ q - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2) ∧
      (∀ q < ℓ, ∀ i < k ^ q,
        (∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i) ∧
        (∀ r < k, ∀ r' < k, r ≠ r' → Disjoint (Pt (q + 1) (k * i + r)) (Pt (q + 1) (k * i + r'))) ∧
        (∀ a ∈ Pt q i, ∃ r < k, a ∈ Pt (q + 1) (k * i + r)) ∧
        (∀ N, (∀ j, #(cls part (Pt q i) j) = N) →
          ∀ r < k, ∀ j, #(cls part (Pt (q + 1) (k * i + r)) j) = (eqSizes N k).getD r 0)) ∧
      ∀ q ≤ ℓ, ∀ i < k ^ q, ∀ v ∈ Pt q i, ∀ j,
        |rd G v (cls part (Pt q i) j) - rd G v (cls part univ j)| ≤ α / 2 := by
  have hk0 : 0 < k := by omega
  have hroom := fun q (hq : q < ℓ) N h1 h2 => room_thetaSched (N := N) hα hα1 hk hq hbig h1 h2
  obtain ⟨Pt, h0, hsize, hsplit⟩ := exists_partSeq G part (by omega : 2 ≤ k) hn
    (thetaSched α k ℓ) ℓ
    (fun q _ => ⟨thetaSched_pos hα hk0 _ _, thetaSched_le_one hα hα1 (by omega) _ _⟩) hroom
  have hrd := partSeq_rd G part (by omega : 2 ≤ k) (thetaSched α k ℓ)
    (fun q _ => ⟨thetaSched_pos hα hk0 _ _, thetaSched_le_one hα hα1 (by omega) _ _⟩)
    (fun q hq N h1 h2 => (hroom q hq N h1 h2).1) Pt h0 hsize
    (fun q hq i hi => (hsplit q hq i hi).1) (fun q hq i hi => (hsplit q hq i hi).2.2.2.1)
    (fun q hq i hi => (hsplit q hq i hi).2.2.2.2)
  refine ⟨Pt, h0, hsize, fun q hq i hi => ⟨(hsplit q hq i hi).1, (hsplit q hq i hi).2.1,
    (hsplit q hq i hi).2.2.1, (hsplit q hq i hi).2.2.2.1⟩, fun q hq i hi v hv j => ?_⟩
  exact (hrd q hq i hi v hv j).trans (sum_thetaSched hα hk0 hq)

end BKLOT
