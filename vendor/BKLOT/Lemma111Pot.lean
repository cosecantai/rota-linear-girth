/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The potential estimate of Lemma 11.1

For the sweep of Corollary 9.4 we need `|U| |W| (1 + q)^D < 2^{s+1}` with `|U|, |W| ≤ 3n`,
`q = 2^11 ρ`, `D ≤ 4 ρ n` and `s ≥ ρ n / (2^9 k) - 1`, which holds for large `n` when
`ρ ≤ 1/(2^32 k)`.
-/

@[expose] public section

namespace BKLOT

theorem one_add_pow_le_exp {q : ℝ} (hq : 0 ≤ q) (D : ℕ) : (1 + q) ^ D ≤ Real.exp (q * D) := by
  calc (1 + q) ^ D ≤ Real.exp q ^ D := pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp q]) D
    _ = Real.exp (q * D) := by rw [← Real.exp_nat_mul]; ring_nf

theorem exp_half_le_two_pow (s : ℕ) : Real.exp ((s : ℝ) / 2) ≤ 2 ^ s := by
  have h : Real.exp (1 / 2) ≤ 2 := by
    have h1 : Real.exp (1 / 2) * Real.exp (-(1 / 2)) = 1 := by
      rw [← Real.exp_add]; norm_num
    have h2 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
      have := Real.add_one_le_exp (-(1 / 2) : ℝ); linarith
    nlinarith [Real.exp_pos (1 / 2)]
  calc Real.exp ((s : ℝ) / 2) = Real.exp (1 / 2) ^ s := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ 2 ^ s := pow_le_pow_left₀ (Real.exp_pos _).le h s

/-- **The potential estimate.** -/
theorem pot_estimate {ρ : ℝ} {k : ℕ} (hk : 1 ≤ k) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / (2 ^ 32 * k)) :
    ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ (a b : ℝ) (D s : ℕ), 0 ≤ a → a ≤ 3 * n → 0 ≤ b → b ≤ 3 * n →
      (D : ℝ) ≤ 4 * ρ * n → ρ * n / (2 ^ 9 * k) ≤ s + 1 →
      a * b * (1 + 2 ^ 11 * ρ) ^ D < 2 ^ (s + 1) := by
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  set c : ℝ := ρ / (2 ^ 12 * k) with hc
  have hc0 : 0 < c := by positivity
  refine ⟨⌈2 ^ 10 / c ^ 3⌉₊ + 1, fun n hn a b D s ha0 ha hb0 hb hD hs => ?_⟩
  have hnR : 2 ^ 10 / c ^ 3 < (n : ℝ) := by
    have := Nat.le_ceil (2 ^ 10 / c ^ 3)
    have h2 : ((⌈2 ^ 10 / c ^ 3⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hnR
  -- `(1 + q)^D ≤ e^{c n}`
  have h1 : (1 + 2 ^ 11 * ρ) ^ D ≤ Real.exp (c * n) := by
    refine (one_add_pow_le_exp (by positivity) D).trans (Real.exp_le_exp.2 ?_)
    have h2 : 2 ^ 11 * ρ * (D : ℝ) ≤ 2 ^ 11 * ρ * (4 * ρ * n) :=
      mul_le_mul_of_nonneg_left hD (by positivity)
    have h3 : 2 ^ 11 * ρ * (4 * ρ * n) ≤ c * n := by
      rw [hc]
      have h4 : ρ * (2 ^ 32 * k) ≤ 1 := by rwa [le_div_iff₀ (by positivity)] at hρ
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have : 0 ≤ ρ * n := by positivity
      nlinarith
    linarith
  -- `2^{s+1} ≥ e^{2 c n}`
  have h2 : Real.exp (2 * c * n) ≤ 2 ^ (s + 1) := by
    refine le_trans (Real.exp_le_exp.2 ?_) (exp_half_le_two_pow (s + 1))
    push_cast
    have : 2 * c * n = ρ * n / (2 ^ 9 * k) / 4 := by rw [hc]; field_simp; ring
    rw [this]
    have : 0 ≤ ρ * n / (2 ^ 9 * k) := by positivity
    linarith
  -- `a b ≤ 9 n² < e^{c n}`
  have h3 : a * b < Real.exp (c * n) := by
    have hab : a * b ≤ 9 * (n : ℝ) ^ 2 := by nlinarith
    have hexp : (c * n) ^ 3 / 6 ≤ Real.exp (c * n) := by
      have := Real.pow_div_factorial_le_exp (c * n) (by positivity) 3
      simpa [Nat.factorial] using this
    have h4 : 9 * (n : ℝ) ^ 2 < (c * n) ^ 3 / 6 := by
      have h5 : 2 ^ 10 < c ^ 3 * n := by
        rw [div_lt_iff₀ (by positivity)] at hnR; linarith
      have : (c * n) ^ 3 / 6 = c ^ 3 * n * n ^ 2 / 6 := by ring
      rw [this]
      have h6 : 0 < (n : ℝ) ^ 2 := by positivity
      nlinarith
    linarith
  calc a * b * (1 + 2 ^ 11 * ρ) ^ D ≤ a * b * Real.exp (c * n) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ < Real.exp (c * n) * Real.exp (c * n) :=
        mul_lt_mul_of_pos_right h3 (Real.exp_pos _)
    _ = Real.exp (2 * c * n) := by rw [← Real.exp_add]; ring_nf
    _ ≤ 2 ^ (s + 1) := h2

end BKLOT
