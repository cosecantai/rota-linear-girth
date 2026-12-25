/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The arithmetic of Lemma 10.1 with explicit asymptotics

The real-number inequalities behind the choice of parameters in `BKLOT.exists_balancing_asymp`.
`T ≥ 1` dominates all constants depending only on `k`, `q ≈ 2^20 T^5/γ'` is the grid size of the
rook graph, `μ = 1/(2^20 k² q⁴ T)` controls the edge balancing graph, and `n ≥ 2^40 T^8 (q+1)^6/(γ' μ)`.
-/

@[expose] public section

namespace BKLOT

/-- The constants of Lemma 10.1. -/
structure BalConst (T kR ε γ' q μ n : ℝ) : Prop where
  hT1 : 1 ≤ T
  hk1 : 1 ≤ kR
  hkT : kR ≤ T
  hγ' : 0 < γ'
  hγ'ε : γ' ≤ ε
  hε4 : ε ≤ 1 / 4
  hkε : 8 ≤ kR * ε
  hq : 2 ^ 20 * T ^ 5 ≤ γ' * q
  hμ0 : 0 < μ
  hμ : μ * (2 ^ 20 * kR ^ 2 * q ^ 4 * T) = 1
  hn : 2 ^ 40 * T ^ 8 * (q + 1) ^ 6 ≤ γ' * μ * n

namespace BalConst

variable {T kR ε γ' q μ n : ℝ} (h : BalConst T kR ε γ' q μ n)
include h

theorem T0 : 0 < T := by linarith [h.hT1]
theorem k0 : 0 < kR := by linarith [h.hk1]
theorem ε0 : 0 < ε := lt_of_lt_of_le h.hγ' h.hγ'ε
theorem γ'4 : γ' ≤ 1 / 4 := h.hγ'ε.trans h.hε4
theorem T5 : 1 ≤ T ^ 5 := one_le_pow₀ h.hT1

theorem γq : 2 ^ 20 ≤ γ' * q := le_trans (by nlinarith only [h.T5]) h.hq

theorem q0 : 0 < q := pos_of_mul_pos_right (by linarith [h.γq]) h.hγ'.le

theorem q1 : 2 ^ 22 ≤ q := by
  have h1 := h.γq
  have : γ' * q ≤ 1 / 4 * q := mul_le_mul_of_nonneg_right h.γ'4 h.q0.le
  linarith

theorem q1' : 1 ≤ q := le_trans (by norm_num) h.q1

theorem kq : 1 ≤ kR ^ 2 * q ^ 4 * T :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h.hk1)
    (one_le_pow₀ h.q1')) h.hT1

theorem μ1 : μ ≤ 1 / 2 ^ 20 := by
  have := h.hμ
  have h2 := h.kq
  have hμ0 := h.hμ0
  rw [le_div_iff₀ (by norm_num)]
  nlinarith only [this, h2, hμ0]

theorem μkR : μ * kR ≤ γ' / 2 ^ 20 := by
  -- `μ k · 2^20 k q⁴ T = 1` and `k q⁴ T ≥ γ' q ≥ ...`; we use `q ≥ 1/γ'`
  have hq' : 1 ≤ γ' * q := le_trans (by nlinarith only [h.T5]) h.hq
  have hk2 : kR ≤ kR ^ 2 := le_self_pow₀ h.hk1 (by norm_num)
  have hq4 : q ≤ q ^ 4 := le_self_pow₀ h.q1' (by norm_num)
  have e := h.hμ
  have hμ0 := h.hμ0
  have hk0 := h.k0
  have hT1 := h.hT1
  have hγ := h.hγ'
  -- `γ' ≥ γ' * (μ 2^20 k² q⁴ T) ≥ μ 2^20 k (γ' q)`, and `γ' q ≥ 1`
  have h1 : μ * kR * 2 ^ 20 * (γ' * q) ≤ γ' := by
    have h2 : μ * kR * 2 ^ 20 * (γ' * q) ≤ μ * (2 ^ 20 * kR ^ 2 * q ^ 4 * T) * γ' := by
      have h3 : kR * q ≤ kR ^ 2 * q ^ 4 * T := by
        have : kR * q ≤ kR ^ 2 * q ^ 4 :=
          mul_le_mul hk2 hq4 h.q0.le (by positivity)
        have : kR ^ 2 * q ^ 4 ≤ kR ^ 2 * q ^ 4 * T := le_mul_of_one_le_right (by positivity) hT1
        linarith
      have h4 : 0 ≤ μ * 2 ^ 20 * γ' := by positivity
      nlinarith only [h3, h4]
    rw [e, one_mul] at h2
    exact h2
  have h5 : μ * kR * 2 ^ 20 ≤ μ * kR * 2 ^ 20 * (γ' * q) :=
    le_mul_of_one_le_right (by positivity) hq'
  rw [le_div_iff₀ (by norm_num)]
  linarith

theorem n0 : 0 < n := by
  have h1 := h.hn
  have : 0 < 2 ^ 40 * T ^ 8 * (q + 1) ^ 6 := by have := h.T0; have := h.q0; positivity
  have h2 : 0 < γ' * μ := mul_pos h.hγ' h.hμ0
  by_contra hc
  push Not at hc
  have : γ' * μ * n ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h2.le hc
  linarith

/-- Absorbing constants into `γ' n`. -/
theorem big (c : ℝ) (hc : c ≤ 2 ^ 40 * T ^ 8 * (q + 1) ^ 6) : c ≤ γ' * μ * n :=
  hc.trans h.hn

theorem bigγ (c : ℝ) (hc : c ≤ 2 ^ 40 * T ^ 8 * (q + 1) ^ 6) : c ≤ γ' * n := by
  have h1 := h.big c hc
  have h2 : γ' * μ * n ≤ γ' * n := by
    have hμ1 : μ ≤ 1 := h.μ1.trans (by norm_num)
    have hγn : 0 ≤ γ' * n := mul_nonneg h.hγ'.le h.n0.le
    have e : γ' * μ * n = (γ' * n) * μ := by ring
    rw [e]
    exact mul_le_of_le_one_right hγn hμ1
  linarith

theorem bign (c : ℝ) (hc : c ≤ 2 ^ 40 * T ^ 8 * (q + 1) ^ 6) : c ≤ n := by
  have h1 := h.bigγ c hc
  have h2 : γ' * n ≤ n := mul_le_of_le_one_left h.n0.le (h.γ'4.trans (by norm_num))
  linarith

/-- `n / k` is large. -/
theorem y_big : 2 ^ 40 * T ^ 7 * (q + 1) ^ 6 ≤ n / kR := by
  rw [le_div_iff₀ h.k0]
  have h1 := h.bign _ le_rfl
  have h2 : 2 ^ 40 * T ^ 7 * (q + 1) ^ 6 * kR ≤ 2 ^ 40 * T ^ 7 * (q + 1) ^ 6 * T :=
    mul_le_mul_of_nonneg_left h.hkT (by have := h.T0; have := h.q0; positivity)
  have e : 2 ^ 40 * T ^ 7 * (q + 1) ^ 6 * T = 2 ^ 40 * T ^ 8 * (q + 1) ^ 6 := by ring
  linarith

theorem y_le : n / kR ≤ ε * n / 8 := by
  rw [div_le_iff₀ h.k0]
  have := h.hkε
  have := h.n0
  nlinarith only [h.hkε, h.n0]

theorem μn : μ * n ≤ n / kR / 2 ^ 20 := by
  have h1 := h.μkR
  have h2 : μ * kR ≤ 1 / 2 ^ 20 := h1.trans (by have := h.γ'4; linarith)
  rw [div_div, le_div_iff₀ (by have := h.k0; positivity)]
  have := h.n0
  nlinarith only [h2, h.n0]

/-- Powers of the constants below `2^40 T^8 (q+1)^6`. -/
theorem pow_le (a : ℝ) (m₁ m₂ : ℕ) (ha0 : 0 ≤ a) (ha : a ≤ 2 ^ 40) (hm₁ : m₁ ≤ 8) (hm₂ : m₂ ≤ 6) :
    a * T ^ m₁ * (q + 1) ^ m₂ ≤ 2 ^ 40 * T ^ 8 * (q + 1) ^ 6 := by
  have h1 : T ^ m₁ ≤ T ^ 8 := pow_le_pow_right₀ h.hT1 hm₁
  have h2 : (q + 1) ^ m₂ ≤ (q + 1) ^ 6 := pow_le_pow_right₀ (by linarith [h.q1']) hm₂
  have h3 : 0 ≤ T ^ m₁ := by have := h.T0; positivity
  have h4 : 0 ≤ (q + 1) ^ m₂ := by have := h.q0; positivity
  have h5 : a * T ^ m₁ ≤ 2 ^ 40 * T ^ 8 := mul_le_mul ha h1 h3 (by norm_num)
  exact mul_le_mul h5 h2 h4 (by have := h.T0; positivity)

theorem cstγ (a : ℝ) (m₁ m₂ : ℕ) (ha0 : 0 ≤ a) (ha : a ≤ 2 ^ 40) (hm₁ : m₁ ≤ 8) (hm₂ : m₂ ≤ 6) :
    a * T ^ m₁ * (q + 1) ^ m₂ ≤ γ' * n := h.bigγ _ (h.pow_le a m₁ m₂ ha0 ha hm₁ hm₂)

theorem csty (a : ℝ) (m₁ m₂ : ℕ) (ha0 : 0 ≤ a) (ha : a ≤ 2 ^ 40) (hm₁ : m₁ ≤ 7) (hm₂ : m₂ ≤ 6) :
    a * T ^ m₁ * (q + 1) ^ m₂ ≤ n / kR := by
  refine le_trans ?_ h.y_big
  have h1 : T ^ m₁ ≤ T ^ 7 := pow_le_pow_right₀ h.hT1 hm₁
  have h2 : (q + 1) ^ m₂ ≤ (q + 1) ^ 6 := pow_le_pow_right₀ (by linarith [h.q1']) hm₂
  have h3 : 0 ≤ T ^ m₁ := by have := h.T0; positivity
  have h4 : 0 ≤ (q + 1) ^ m₂ := by have := h.q0; positivity
  have h5 : a * T ^ m₁ ≤ 2 ^ 40 * T ^ 7 := mul_le_mul ha h1 h3 (by norm_num)
  exact mul_le_mul h5 h2 h4 (by have := h.T0; positivity)

/-- The bound on `Δe`. -/
theorem De_bound {θ₁ K A O : ℝ} (hK0 : 0 ≤ K) (hKT : K ≤ T) (hA0 : 0 ≤ A) (hAT : A ≤ T)
    (hO0 : 0 ≤ O) (hOT : O ≤ T) (hθ0 : 0 ≤ θ₁) (hθhi : θ₁ ≤ μ / (16 * T ^ 2) * n + 1) :
    (θ₁ + K) + (θ₁ + A + O * (θ₁ + K) * A) ≤ μ * n / 4 + 6 * T ^ 3 := by
  have hT1 := h.hT1
  have hT0 := h.T0
  have h1 : O * (θ₁ + K) * A ≤ T * (θ₁ + T) * T := by
    have : O * (θ₁ + K) ≤ T * (θ₁ + T) := mul_le_mul hOT (by linarith) (by linarith) (by linarith)
    exact mul_le_mul this hAT hA0 (by positivity)
  have h2 : (2 + T ^ 2) * θ₁ ≤ (2 + T ^ 2) * (μ / (16 * T ^ 2) * n + 1) :=
    mul_le_mul_of_nonneg_left hθhi (by positivity)
  have h3 : (2 + T ^ 2) * (μ / (16 * T ^ 2) * n) ≤ μ * n / 4 := by
    have hmn : 0 ≤ μ * n := by have := h.hμ0; have := h.n0; positivity
    have e : (2 + T ^ 2) * (μ / (16 * T ^ 2) * n) = (μ * n) * ((2 + T ^ 2) / (16 * T ^ 2)) := by
      field_simp
    rw [e]
    have : (2 + T ^ 2) / (16 * T ^ 2) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hT1]
    nlinarith only [this, hmn]
  have h4 : 2 + T ^ 2 + 2 * T + T ^ 3 ≤ 6 * T ^ 3 := by nlinarith only [hT1]
  nlinarith only [h1, h2, h3, h4, hθ0, hK0, hKT, hA0, hAT]

/-- The bound on `Δd`. -/
theorem Dd_bound {θ₃ B A RD : ℝ} (hB0 : 0 ≤ B) (hBT : B ≤ T) (hA0 : 0 ≤ A) (hAT : A ≤ T)
    (hθ0 : 0 ≤ θ₃) (hθhi : θ₃ ≤ γ' / (64 * T) * n + 1) (hR0 : 0 ≤ RD)
    (hRD : RD ≤ γ' * n / (2 ^ 18 * T ^ 5) + kR * (q + 1)) :
    (θ₃ + B + 2 * RD * B) + (θ₃ + A + 2 * (θ₃ + B + 2 * RD * B) * A) ≤
      γ' * n / 12 + 16 * T ^ 3 * (q + 1) := by
  have hT1 := h.hT1
  have hT0 := h.T0
  have hq1 := h.q1'
  have hγn : 0 ≤ γ' * n := by have := h.hγ'; have := h.n0; positivity
  -- `X = θ₃ + B + 2 RD B ≤ θ₃ + T + 2 RD T`
  have hX : θ₃ + B + 2 * RD * B ≤ θ₃ + T + 2 * RD * T := by
    have : RD * B ≤ RD * T := mul_le_mul_of_nonneg_left hBT hR0
    linarith
  have hX0 : 0 ≤ θ₃ + B + 2 * RD * B := by positivity
  have h1 : 2 * (θ₃ + B + 2 * RD * B) * A ≤ 2 * (θ₃ + T + 2 * RD * T) * T :=
    mul_le_mul (by linarith) hAT hA0 (by positivity)
  -- the `θ₃` part
  have ht : θ₃ * (3 * T) ≤ 3 * γ' * n / 64 + 3 * T := by
    have : θ₃ * (3 * T) ≤ (γ' / (64 * T) * n + 1) * (3 * T) :=
      mul_le_mul_of_nonneg_right hθhi (by positivity)
    have e : (γ' / (64 * T) * n + 1) * (3 * T) = 3 * γ' * n / 64 + 3 * T := by
      field_simp
    linarith
  have ht' : θ₃ ≤ γ' * n / 64 + 1 := by
    have : γ' / (64 * T) * n ≤ γ' * n / 64 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hγn, hT1]
    linarith
  -- the `RD` part
  have hr : RD * T ^ 2 * 6 ≤ γ' * n / 2 ^ 15 + 6 * T ^ 3 * (q + 1) := by
    have h2 : RD * T ^ 2 * 6 ≤ (γ' * n / (2 ^ 18 * T ^ 5) + kR * (q + 1)) * T ^ 2 * 6 := by
      have : 0 ≤ T ^ 2 * 6 := by positivity
      nlinarith only [hRD, this]
    have h3 : γ' * n / (2 ^ 18 * T ^ 5) * T ^ 2 * 6 ≤ γ' * n / 2 ^ 15 := by
      have e : γ' * n / (2 ^ 18 * T ^ 5) * T ^ 2 * 6 = 6 * (γ' * n) / (2 ^ 18 * T ^ 3) := by
        field_simp
      rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : 1 ≤ T ^ 3 := one_le_pow₀ hT1
      nlinarith only [this, hγn]
    have h4 : kR * (q + 1) * T ^ 2 * 6 ≤ 6 * T ^ 3 * (q + 1) := by
      have : kR * T ^ 2 ≤ T * T ^ 2 := mul_le_mul_of_nonneg_right h.hkT (by positivity)
      have hq0 : 0 ≤ q + 1 := by linarith
      nlinarith only [this, hq0]
    linarith
  have hT2 : 6 * T + 2 * T ^ 2 ≤ 10 * T ^ 3 * (q + 1) := by
    have : T ^ 3 ≤ T ^ 3 * (q + 1) := le_mul_of_one_le_right (by positivity) (by linarith)
    nlinarith only [hT1, this]
  have p1 : θ₃ ≤ θ₃ * T := le_mul_of_one_le_right hθ0 hT1
  have p2 : RD * T ≤ RD * T ^ 2 := mul_le_mul_of_nonneg_left (by nlinarith only [hT1]) hR0
  have p3 : RD * B ≤ RD * T := mul_le_mul_of_nonneg_left hBT hR0
  have e1 : 2 * (θ₃ + T + 2 * RD * T) * T = 2 * (θ₃ * T) + 2 * T ^ 2 + 4 * (RD * T ^ 2) := by ring
  have e2 : θ₃ * (3 * T) = 3 * (θ₃ * T) := by ring
  linarith

theorem y0 : 0 ≤ n / kR := div_nonneg h.n0.le h.k0.le

theorem kn : kR ≤ n := by
  have := h.bign (2 ^ 40 * T ^ 1 * (q + 1) ^ 0) (h.pow_le _ 1 0 (by norm_num) le_rfl (by norm_num)
    (by norm_num))
  have hT1 := h.hT1
  simp only [pow_one, pow_zero, mul_one] at this
  linarith [h.hkT]

theorem ny : n = n / kR * kR := by field_simp [h.k0.ne']

/-- `1/T ≤ ε/8`. -/
theorem Tε : 8 ≤ T * ε := by
  have := h.hkε; have := h.hkT; have := h.ε0
  nlinarith only [h.hkε, h.hkT, h.ε0]

theorem μq4 : μ * q ^ 4 * n ≤ n / kR / 2 ^ 20 := by
  have e := h.hμ
  have hk1 := h.hk1
  have hT1 := h.hT1
  have hn := h.n0
  rw [div_div, le_div_iff₀ (by have := h.k0; positivity)]
  have h1 : μ * q ^ 4 * (2 ^ 20 * kR ^ 2 * T) = 1 := by rw [← e]; ring
  have h2 : kR ≤ kR ^ 2 * T := by
    have : kR ≤ kR ^ 2 := le_self_pow₀ hk1 (by norm_num)
    have : kR ^ 2 ≤ kR ^ 2 * T := le_mul_of_one_le_right (by positivity) hT1
    linarith
  have h3 : 0 ≤ μ * q ^ 4 := by have := h.hμ0; positivity
  have h4 : μ * q ^ 4 * (2 ^ 20 * kR) ≤ 1 := by nlinarith only [h1, h2, h3]
  have : μ * q ^ 4 * n * (kR * 2 ^ 20) = μ * q ^ 4 * (2 ^ 20 * kR) * n := by ring
  rw [this]
  nlinarith only [h4, hn]

/-- **Room condition (1).** -/
theorem room1 {θ₁ K σ c₀ ℓ X : ℝ} (hK0 : 0 ≤ K) (hKT : K ≤ T)
    (hθlo : μ / (16 * T ^ 2) * n ≤ θ₁) (hθhi : θ₁ ≤ μ / (16 * T ^ 2) * n + 1)
    (hσ : σ ≤ (1 / 4 - ε) * (n / kR + 1)) (hc₀ : n / kR - 1 ≤ c₀) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ 27 * kR ^ 2 * (μ / (2 ^ 14 * T ^ 6 * kR ^ 2) * n) * (n / kR + 1))
    (hX : X ≤ 2 * ℓ * K ^ 2 / θ₁) :
    2 * (θ₁ + K + 0 * K) + X + K + 2 * (σ + 1) < c₀ := by
  have hT1 := h.hT1
  have hT0 := h.T0
  have hμn : 0 < μ * n := mul_pos h.hμ0 h.n0
  have hy0 := h.y0
  have ha : 0 < μ / (16 * T ^ 2) * n := by have := h.hμ0; have := h.n0; positivity
  have hθ0 : 0 < θ₁ := lt_of_lt_of_le ha hθlo
  -- the quotient
  have hℓ' : 2 * ℓ * K ^ 2 ≤ 54 * (μ * n) * (n / kR + 1) / (2 ^ 14 * T ^ 4) := by
    have h1 : K ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hK0 hKT 2
    have h2 : 2 * ℓ * K ^ 2 ≤ 2 * ℓ * T ^ 2 := mul_le_mul_of_nonneg_left h1 (by positivity)
    have e : 27 * kR ^ 2 * (μ / (2 ^ 14 * T ^ 6 * kR ^ 2) * n) * (n / kR + 1) =
        27 * (μ * n) * (n / kR + 1) / (2 ^ 14 * T ^ 6) := by
      field_simp [h.k0.ne']
    rw [e] at hℓ
    have h3 : 2 * ℓ * T ^ 2 ≤ 2 * (27 * (μ * n) * (n / kR + 1) / (2 ^ 14 * T ^ 6)) * T ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have e2 : 2 * (27 * (μ * n) * (n / kR + 1) / (2 ^ 14 * T ^ 6)) * T ^ 2 =
        54 * (μ * n) * (n / kR + 1) / (2 ^ 14 * T ^ 4) := by field_simp; ring
    linarith
  have hX' : X ≤ (n / kR + 1) / 16 := by
    refine hX.trans ?_
    rw [div_le_iff₀ hθ0]
    refine hℓ'.trans ?_
    have h1 : 54 * (μ * n) * (n / kR + 1) / (2 ^ 14 * T ^ 4) =
        (n / kR + 1) / 16 * (μ / (16 * T ^ 2) * n) * (54 * 256 / (2 ^ 14 * T ^ 2)) := by
      field_simp; ring
    rw [h1]
    have h2 : 54 * 256 / (2 ^ 14 * T ^ 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith only [hT1]
    have h3 : 0 ≤ (n / kR + 1) / 16 * (μ / (16 * T ^ 2) * n) := by positivity
    have h4 : (n / kR + 1) / 16 * (μ / (16 * T ^ 2) * n) ≤ (n / kR + 1) / 16 * θ₁ :=
      mul_le_mul_of_nonneg_left hθlo (by positivity)
    nlinarith only [h2, h3, h4]
  -- `θ₁` is small
  have hθy : θ₁ ≤ n / kR / 2 ^ 20 + 1 := by
    have h1 : μ / (16 * T ^ 2) * n ≤ μ * n := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      have h16 : 1 ≤ 16 * T ^ 2 := by nlinarith only [hT1]
      nlinarith only [hμn, h16]
    have h2 : μ * n ≤ n / kR / 2 ^ 20 := by
      have := h.μn; linarith
    linarith
  have hyT : 2 ^ 40 * T ^ 1 * (q + 1) ^ 0 ≤ n / kR :=
    h.csty _ 1 0 (by norm_num) le_rfl (by norm_num) (by norm_num)
  simp only [pow_one, pow_zero, mul_one] at hyT
  have hεy : 0 ≤ ε * (n / kR + 1) := by have := h.ε0; positivity
  nlinarith only [hX', hθy, hσ, hc₀, hyT, hεy, hK0, hKT, hT1]

/-- **Room condition (2).** -/
theorem room2 {θ₁ K A O σ cm ℓ X : ℝ} (hK0 : 0 ≤ K) (hKT : K ≤ T) (hA0 : 0 ≤ A) (hAT : A ≤ T)
    (hO0 : 0 ≤ O) (hOT : O ≤ T)
    (hθlo : μ / (16 * T ^ 2) * n ≤ θ₁) (hθhi : θ₁ ≤ μ / (16 * T ^ 2) * n + 1)
    (hσ : σ ≤ (1 / 4 - ε) * (n / kR + 1)) (hcm : cm ≤ n / kR + 1) (hℓ0 : 0 ≤ ℓ)
    (hℓ : ℓ ≤ 27 * kR ^ 2 * (μ / (2 ^ 14 * T ^ 6 * kR ^ 2) * n) * (n / kR + 1))
    (hX : X ≤ 2 * (ℓ * O) * A ^ 2 / θ₁) :
    4 * (θ₁ + A + O * (θ₁ + K + 0 * K) * A) + X + A +
      4 * (kR * σ + cm + (θ₁ + K + 0 * K)) + 4 + K < n := by
  have hT1 := h.hT1
  have hT0 := h.T0
  have hμn : 0 < μ * n := mul_pos h.hμ0 h.n0
  have hy0 := h.y0
  have ha : 0 < μ / (16 * T ^ 2) * n := by have := h.hμ0; have := h.n0; positivity
  have hθ0 : 0 < θ₁ := lt_of_lt_of_le ha hθlo
  have hε := h.ε0
  -- the quotient
  have hX' : X ≤ (n / kR + 1) * ε / 128 := by
    refine hX.trans ?_
    rw [div_le_iff₀ hθ0]
    have h1 : 2 * (ℓ * O) * A ^ 2 ≤ 2 * ℓ * T ^ 3 := by
      have : O * A ^ 2 ≤ T * T ^ 2 :=
        mul_le_mul hOT (pow_le_pow_left₀ hA0 hAT 2) (by positivity) (by positivity)
      have e : 2 * (ℓ * O) * A ^ 2 = 2 * ℓ * (O * A ^ 2) := by ring
      rw [e]
      have e2 : T * T ^ 2 = T ^ 3 := by ring
      rw [e2] at this
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have e : 27 * kR ^ 2 * (μ / (2 ^ 14 * T ^ 6 * kR ^ 2) * n) * (n / kR + 1) =
        27 * (μ * n) * (n / kR + 1) / (2 ^ 14 * T ^ 6) := by
      field_simp [h.k0.ne']
    rw [e] at hℓ
    have h2 : 2 * ℓ * T ^ 3 ≤ 2 * (27 * (μ * n) * (n / kR + 1) / (2 ^ 14 * T ^ 6)) * T ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h3 : 2 * (27 * (μ * n) * (n / kR + 1) / (2 ^ 14 * T ^ 6)) * T ^ 3 =
        (n / kR + 1) * ε / 128 * (μ / (16 * T ^ 2) * n) * (54 * 16 * 128 / (2 ^ 14 * T * ε)) := by
      field_simp
      ring
    have h4 : 54 * 16 * 128 / (2 ^ 14 * T * ε) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := h.Tε
      nlinarith only [this]
    have h5 : 0 ≤ (n / kR + 1) * ε / 128 * (μ / (16 * T ^ 2) * n) := by positivity
    have h6 : (n / kR + 1) * ε / 128 * (μ / (16 * T ^ 2) * n) ≤ (n / kR + 1) * ε / 128 * θ₁ :=
      mul_le_mul_of_nonneg_left hθlo (by positivity)
    nlinarith only [h1, h2, h3, h4, h5, h6]
  -- the terms in `θ₁`
  have hOθ : O * (θ₁ + K + 0 * K) * A ≤ T ^ 2 * θ₁ + T ^ 3 := by
    have : O * (θ₁ + K + 0 * K) ≤ T * (θ₁ + T) :=
      mul_le_mul hOT (by linarith) (by linarith) (by linarith)
    have h2 : O * (θ₁ + K + 0 * K) * A ≤ T * (θ₁ + T) * T :=
      mul_le_mul this hAT hA0 (by positivity)
    nlinarith only [h2]
  have hθμ : (8 + 4 * T ^ 2) * θ₁ ≤ μ * n + 8 + 4 * T ^ 2 := by
    have h1 : (8 + 4 * T ^ 2) * θ₁ ≤ (8 + 4 * T ^ 2) * (μ / (16 * T ^ 2) * n + 1) :=
      mul_le_mul_of_nonneg_left hθhi (by positivity)
    have h2 : (8 + 4 * T ^ 2) * (μ / (16 * T ^ 2) * n) ≤ μ * n := by
      have e : (8 + 4 * T ^ 2) * (μ / (16 * T ^ 2) * n) = (μ * n) * ((8 + 4 * T ^ 2) / (16 * T ^ 2)) := by
        field_simp
      rw [e]
      have : (8 + 4 * T ^ 2) / (16 * T ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith only [hT1]
      nlinarith only [this, hμn]
    nlinarith only [h1, h2]
  -- the other terms
  have hkσ : kR * σ ≤ (1 / 4 - ε) * (n + kR) := by
    have : kR * σ ≤ kR * ((1 / 4 - ε) * (n / kR + 1)) := mul_le_mul_of_nonneg_left hσ h.k0.le
    have e : kR * ((1 / 4 - ε) * (n / kR + 1)) = (1 / 4 - ε) * (n + kR) := by field_simp [h.k0.ne']
    linarith
  have hyε := h.y_le
  have hμy : μ * n ≤ ε * n / 2 ^ 20 := by
    have h1 := h.μn
    have h2 : n / kR / 2 ^ 20 ≤ ε * n / 8 / 2 ^ 20 := by linarith
    linarith
  have hεy : (n / kR + 1) * ε / 128 ≤ ε * n / 1024 + 1 := by
    have h1 : (n / kR) * ε ≤ ε * n / 8 * ε := mul_le_mul_of_nonneg_right hyε hε.le
    have h2 : ε * n / 8 * ε ≤ ε * n / 8 := by
      have : 0 ≤ ε * n / 8 := by have := h.n0; positivity
      nlinarith only [this, h.hε4, hε]
    have : (n / kR + 1) * ε = n / kR * ε + ε := by ring
    nlinarith only [h1, h2, this, h.hε4, hε]
  have hcst : 64 * T ^ 3 * (q + 1) ^ 1 ≤ γ' * n := h.cstγ _ 3 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hq1 := h.q1'
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT1
  have hT32 : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT31 : T ≤ T ^ 3 := le_self_pow₀ hT1 (by norm_num)
  have hγ := h.hγ'ε
  have hγn : γ' * n ≤ ε * n := mul_le_mul_of_nonneg_right hγ h.n0.le
  have hkT := h.hkT
  have hcst' : T ^ 3 * 2 ≤ T ^ 3 * (q + 1) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  simp only [pow_one] at hcst
  nlinarith only [hX', hOθ, hθμ, hkσ, hcm, hyε, hμy, hεy, hcst, hcst', hT3, hT32, hT31, hγn,
    hkT, hT1, hε, h.hε4, hK0, hKT, hA0, hAT, hθ0, h.n0]

/-- The quotient `n · RD / θ₃` of the degree balancing graph. -/
theorem rook_quot {θ₃ RD : ℝ} (hθlo : γ' / (64 * T) * n ≤ θ₃) (hR0 : 0 ≤ RD)
    (hRD : RD ≤ γ' * n / (2 ^ 18 * T ^ 5) + kR * (q + 1)) :
    n * RD * T ^ 2 / θ₃ ≤ n / (2 ^ 12 * T ^ 2) + μ * n := by
  have hT1 := h.hT1
  have hT0 := h.T0
  have hγ := h.hγ'
  have hn := h.n0
  have ha : 0 < γ' / (64 * T) * n := by positivity
  have hθ0 : 0 < θ₃ := lt_of_lt_of_le ha hθlo
  rw [div_le_iff₀ hθ0]
  -- `n RD T² ≤ (n/(2^12 T²) + μ n) · γ' n/(64 T)`
  have h1 : n * RD * T ^ 2 ≤ n * (γ' * n / (2 ^ 18 * T ^ 5) + kR * (q + 1)) * T ^ 2 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hRD hn.le) (by positivity)
  have e1 : n * (γ' * n / (2 ^ 18 * T ^ 5) + kR * (q + 1)) * T ^ 2 =
      (n / (2 ^ 12 * T ^ 2)) * (γ' / (64 * T) * n) + n * kR * (q + 1) * T ^ 2 := by
    field_simp; ring
  -- the constant part is absorbed by `μ n`
  have h2 : n * kR * (q + 1) * T ^ 2 ≤ μ * n * (γ' / (64 * T) * n) := by
    have h3 : 64 * T ^ 4 * (q + 1) ^ 1 ≤ γ' * μ * n :=
      h.big _ (h.pow_le _ 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
    simp only [pow_one] at h3
    have h4 : kR * (q + 1) * T ^ 2 ≤ T * (q + 1) * T ^ 2 := by
      have : 0 ≤ (q + 1) * T ^ 2 := by have := h.q0; positivity
      nlinarith only [h.hkT, this]
    have e2 : μ * n * (γ' / (64 * T) * n) = n * (γ' * μ * n) / (64 * T) := by field_simp
    rw [e2, le_div_iff₀ (by positivity)]
    have : n * kR * (q + 1) * T ^ 2 * (64 * T) ≤ n * (64 * T ^ 4 * (q + 1)) := by
      have : kR * (q + 1) * T ^ 2 * (64 * T) ≤ 64 * T ^ 4 * (q + 1) := by
        have hq : 0 ≤ q + 1 := by have := h.q0; linarith
        nlinarith only [h4, hT0, hq]
      nlinarith only [this, hn]
    nlinarith only [this, h3, hn]
  have e3 : (n / (2 ^ 12 * T ^ 2) + μ * n) * θ₃ ≥
      (n / (2 ^ 12 * T ^ 2) + μ * n) * (γ' / (64 * T) * n) :=
    mul_le_mul_of_nonneg_left hθlo (by have := h.hμ0; positivity)
  nlinarith only [h1, e1, h2, e3]

/-- **Room condition (3).** -/
theorem room3 {θ₃ B RD σ c₀ De X : ℝ} (hB0 : 0 ≤ B) (hBT : B ≤ T)
    (hθlo : γ' / (64 * T) * n ≤ θ₃) (hθhi : θ₃ ≤ γ' / (64 * T) * n + 1) (hR0 : 0 ≤ RD)
    (hRD : RD ≤ γ' * n / (2 ^ 18 * T ^ 5) + kR * (q + 1))
    (hσ : σ ≤ (1 / 4 - ε) * (n / kR + 1)) (hc₀ : n / kR - 1 ≤ c₀)
    (hDe : De ≤ μ * n / 4 + 6 * T ^ 3) (hX : X ≤ 2 * (3 * n * RD) * B ^ 2 / θ₃) :
    2 * (θ₃ + B + 2 * RD * B) + X + B + 2 * (σ + De + 1) < c₀ := by
  have hT1 := h.hT1
  have hT0 := h.T0
  have hγ := h.hγ'
  have hn := h.n0
  have hy0 := h.y0
  have ha : 0 < γ' / (64 * T) * n := by positivity
  have hθ0 : 0 < θ₃ := lt_of_lt_of_le ha hθlo
  have hkT := h.hkT
  -- the quotient
  have hX' : X ≤ 6 * (n / (2 ^ 12 * T ^ 2) + μ * n) := by
    refine hX.trans ?_
    have h1 : 2 * (3 * n * RD) * B ^ 2 ≤ 6 * (n * RD * T ^ 2) := by
      have : B ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hB0 hBT 2
      have : 0 ≤ n * RD := by positivity
      nlinarith only [this, ‹B ^ 2 ≤ T ^ 2›]
    have h2 := h.rook_quot hθlo hR0 hRD
    calc 2 * (3 * n * RD) * B ^ 2 / θ₃ ≤ 6 * (n * RD * T ^ 2) / θ₃ :=
          div_le_div_of_nonneg_right h1 hθ0.le
      _ = 6 * (n * RD * T ^ 2 / θ₃) := by ring
      _ ≤ 6 * (n / (2 ^ 12 * T ^ 2) + μ * n) := by linarith
  have hny : n / (2 ^ 12 * T ^ 2) ≤ n / kR / 2 ^ 12 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left hn.le (by have := h.k0; positivity)
    have : kR ≤ T ^ 2 := le_trans hkT (le_self_pow₀ hT1 (by norm_num))
    linarith
  have hμy := h.μn
  -- `θ₃` and `RD` are small
  have hθy : θ₃ ≤ n / kR / 256 + 1 := by
    have : γ' / (64 * T) * n ≤ n / kR / 256 := by
      rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ (by positivity) (by have := h.k0; positivity)]
      have h4 := h.γ'4
      have : γ' * kR ≤ 1 / 4 * T := mul_le_mul h4 hkT h.k0.le (by norm_num)
      nlinarith only [this, hn]
    linarith
  have hRDy : 4 * RD * T ≤ n / kR / 2 ^ 16 + 4 * T ^ 2 * (q + 1) := by
    have h1 : 4 * RD * T ≤ 4 * (γ' * n / (2 ^ 18 * T ^ 5) + kR * (q + 1)) * T :=
      mul_le_mul_of_nonneg_right (by linarith) hT0.le
    have h2 : 4 * (γ' * n / (2 ^ 18 * T ^ 5)) * T ≤ n / kR / 2 ^ 16 := by
      have e : 4 * (γ' * n / (2 ^ 18 * T ^ 5)) * T = γ' * n / (2 ^ 16 * T ^ 4) := by
        field_simp; ring
      rw [e, div_div, div_le_div_iff₀ (by positivity) (by have := h.k0; positivity)]
      have : γ' * kR ≤ 1 / 4 * T ^ 4 := by
        have : kR ≤ T ^ 4 := le_trans hkT (le_self_pow₀ hT1 (by norm_num))
        exact mul_le_mul h.γ'4 this h.k0.le (by norm_num)
      have hT4n : 0 ≤ T ^ 4 * n := by positivity
      nlinarith only [this, hn, hT4n]
    have h3 : 4 * (kR * (q + 1)) * T ≤ 4 * T ^ 2 * (q + 1) := by
      have : 0 ≤ (q + 1) * T := by have := h.q0; positivity
      nlinarith only [hkT, this]
    nlinarith only [h1, h2, h3]
  have hBRD : 2 * (2 * RD * B) ≤ 4 * RD * T := by
    have : RD * B ≤ RD * T := mul_le_mul_of_nonneg_left hBT hR0
    linarith
  have hcst : 2 ^ 6 * T ^ 3 * (q + 1) ^ 1 ≤ n / kR / 4 := by
    have := h.csty (2 ^ 8) 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    linarith
  simp only [pow_one] at hcst
  have hT2q : T ^ 2 * (q + 1) ≤ T ^ 3 * (q + 1) := by
    have : T ^ 2 ≤ T ^ 3 := pow_le_pow_right₀ hT1 (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by have := h.q0; linarith)
  have hT3q : T ^ 3 ≤ T ^ 3 * (q + 1) := le_mul_of_one_le_right (by positivity) (by linarith [h.q0])
  have hT13 : T ≤ T ^ 3 := le_self_pow₀ hT1 (by norm_num)
  have hεy : 0 ≤ ε * (n / kR + 1) := by have := h.ε0; positivity
  nlinarith only [hX', hny, hμy, hθy, hRDy, hBRD, hcst, hT2q, hT3q, hT13, hσ, hc₀, hDe, hεy,
    hB0, hBT, hT1, hy0]

/-- `RD T² ≤ γ' n/2^18 + T³ (q+1)`. -/
theorem rd_T2 {RD : ℝ} (hR0 : 0 ≤ RD) (hRD : RD ≤ γ' * n / (2 ^ 18 * T ^ 5) + kR * (q + 1)) :
    RD * T ^ 2 ≤ γ' * n / 2 ^ 18 + T ^ 3 * (q + 1) := by
  have hT1 := h.hT1
  have hT0 := h.T0
  have hγn : 0 ≤ γ' * n := by have := h.hγ'; have := h.n0; positivity
  have h1 : RD * T ^ 2 ≤ (γ' * n / (2 ^ 18 * T ^ 5) + kR * (q + 1)) * T ^ 2 :=
    mul_le_mul_of_nonneg_right hRD (by positivity)
  have h2 : γ' * n / (2 ^ 18 * T ^ 5) * T ^ 2 ≤ γ' * n / 2 ^ 18 := by
    have e : γ' * n / (2 ^ 18 * T ^ 5) * T ^ 2 = γ' * n / 2 ^ 18 / T ^ 3 := by field_simp
    rw [e]
    exact div_le_self (by positivity) (one_le_pow₀ hT1)
  have h3 : kR * (q + 1) * T ^ 2 ≤ T ^ 3 * (q + 1) := by
    have : 0 ≤ (q + 1) * T ^ 2 := by have := h.q0; positivity
    nlinarith only [h.hkT, this]
  nlinarith only [h1, h2, h3]

/-- **Room condition (4).** -/
theorem room4 {θ₃ A B RD σ De cm X : ℝ} (hA0 : 0 ≤ A) (hAT : A ≤ T) (hB0 : 0 ≤ B) (hBT : B ≤ T)
    (hθlo : γ' / (64 * T) * n ≤ θ₃) (hθhi : θ₃ ≤ γ' / (64 * T) * n + 1) (hR0 : 0 ≤ RD)
    (hRD : RD ≤ γ' * n / (2 ^ 18 * T ^ 5) + kR * (q + 1))
    (hσ : σ ≤ (1 / 4 - ε) * (n / kR + 1)) (hcm : cm ≤ n / kR + 1)
    (hDe : De ≤ μ * n / 4 + 6 * T ^ 3) (hDe0 : 0 ≤ De)
    (hX : X ≤ 2 * (3 * n * RD * 2) * A ^ 2 / θ₃) :
    4 * (θ₃ + A + 2 * (θ₃ + B + 2 * RD * B) * A) + X + A +
      4 * (kR * (σ + De) + cm + (θ₃ + B + 2 * RD * B)) + 4 + B < n := by
  have hT1 := h.hT1
  have hT0 := h.T0
  have hγ := h.hγ'
  have hn := h.n0
  have hε := h.ε0
  have ha : 0 < γ' / (64 * T) * n := by positivity
  have hθ0 : 0 < θ₃ := lt_of_lt_of_le ha hθlo
  have hkT := h.hkT
  -- the quotient
  have hX' : X ≤ 12 * (n / (2 ^ 12 * T ^ 2) + μ * n) := by
    refine hX.trans ?_
    have h1 : 2 * (3 * n * RD * 2) * A ^ 2 ≤ 12 * (n * RD * T ^ 2) := by
      have : A ^ 2 ≤ T ^ 2 := pow_le_pow_left₀ hA0 hAT 2
      have : 0 ≤ n * RD := by positivity
      nlinarith only [this, ‹A ^ 2 ≤ T ^ 2›]
    have h2 := h.rook_quot hθlo hR0 hRD
    calc 2 * (3 * n * RD * 2) * A ^ 2 / θ₃ ≤ 12 * (n * RD * T ^ 2) / θ₃ :=
          div_le_div_of_nonneg_right h1 hθ0.le
      _ = 12 * (n * RD * T ^ 2 / θ₃) := by ring
      _ ≤ 12 * (n / (2 ^ 12 * T ^ 2) + μ * n) := by linarith
  have hnT : n / (2 ^ 12 * T ^ 2) ≤ ε * n / 2 ^ 15 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have := h.Tε
    have : 8 ≤ T ^ 2 * ε := by nlinarith only [this, hT1, hε]
    nlinarith only [this, hn]
  have hμn : μ * n ≤ ε * n / 2 ^ 23 := by
    have h1 := h.μn
    have h2 := h.y_le
    linarith
  have hkσ : kR * σ ≤ (1 / 4 - ε) * (n + kR) := by
    have : kR * σ ≤ kR * ((1 / 4 - ε) * (n / kR + 1)) := mul_le_mul_of_nonneg_left hσ h.k0.le
    have e : kR * ((1 / 4 - ε) * (n / kR + 1)) = (1 / 4 - ε) * (n + kR) := by field_simp [h.k0.ne']
    linarith
  have hkDe : kR * De ≤ ε * n / 2 ^ 22 + 6 * T ^ 4 := by
    have h1 : kR * De ≤ kR * (μ * n / 4 + 6 * T ^ 3) := mul_le_mul_of_nonneg_left hDe h.k0.le
    have h2 : kR * (μ * n) ≤ ε * n / 2 ^ 20 := by
      have := h.μkR
      have h3 : μ * kR ≤ ε / 2 ^ 20 := this.trans (by linarith [h.hγ'ε])
      have e : kR * (μ * n) = (μ * kR) * n := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_right h3 hn.le
      linarith
    have h4 : kR * T ^ 3 ≤ T ^ 4 := by
      have : kR * T ^ 3 ≤ T * T ^ 3 := mul_le_mul_of_nonneg_right hkT (by positivity)
      nlinarith only [this]
    nlinarith only [h1, h2, h4]
  have hyε := h.y_le
  have hθn : θ₃ ≤ ε * n / 64 + 1 := by
    have : γ' / (64 * T) * n ≤ ε * n / 64 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : γ' * n ≤ ε * n := mul_le_mul_of_nonneg_right h.hγ'ε hn.le
      have : 0 ≤ ε * n := by positivity
      nlinarith only [‹γ' * n ≤ ε * n›, this, hT1]
    linarith
  have hθT : θ₃ * T ≤ ε * n / 64 + T := by
    have : θ₃ * T ≤ (γ' / (64 * T) * n + 1) * T := mul_le_mul_of_nonneg_right hθhi hT0.le
    have e : (γ' / (64 * T) * n + 1) * T = γ' * n / 64 + T := by field_simp
    have : γ' * n ≤ ε * n := mul_le_mul_of_nonneg_right h.hγ'ε hn.le
    linarith
  have hr := h.rd_T2 hR0 hRD
  have hRB : RD * B ≤ RD * T ^ 2 := by
    have : B ≤ T ^ 2 := le_trans hBT (le_self_pow₀ hT1 (by norm_num))
    exact mul_le_mul_of_nonneg_left this hR0
  have hRBA : RD * B * A ≤ RD * T ^ 2 := by
    have : RD * B * A ≤ RD * T * T := by
      have : RD * B ≤ RD * T := mul_le_mul_of_nonneg_left hBT hR0
      exact mul_le_mul this hAT hA0 (by positivity)
    nlinarith only [this]
  have hθA : θ₃ * A ≤ θ₃ * T := mul_le_mul_of_nonneg_left hAT hθ0.le
  have hBA : B * A ≤ T ^ 2 := by nlinarith only [hB0, hBT, hA0, hAT]
  have hγn : γ' * n ≤ ε * n := mul_le_mul_of_nonneg_right h.hγ'ε hn.le
  have hcst : 2 ^ 8 * T ^ 4 * (q + 1) ^ 1 ≤ γ' * n :=
    h.cstγ _ 4 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_one] at hcst
  have hT4 : T ^ 3 * (q + 1) ≤ T ^ 4 * (q + 1) := by
    have : T ^ 3 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
    exact mul_le_mul_of_nonneg_right this (by have := h.q0; linarith)
  have hT4' : T ^ 4 ≤ T ^ 4 * (q + 1) := le_mul_of_one_le_right (by positivity) (by linarith [h.q0])
  have hT24 : T ^ 2 ≤ T ^ 4 := pow_le_pow_right₀ hT1 (by norm_num)
  have hT14 : T ≤ T ^ 4 := le_self_pow₀ hT1 (by norm_num)
  have hk4 : kR ≤ T ^ 4 := le_trans hkT hT14
  have e1 : 4 * (θ₃ + A + 2 * (θ₃ + B + 2 * RD * B) * A) = 4 * θ₃ + 4 * A + 8 * (θ₃ * A) +
      8 * (B * A) + 16 * (RD * B * A) := by ring
  have e2 : 4 * (kR * (σ + De) + cm + (θ₃ + B + 2 * RD * B)) = 4 * (kR * σ) + 4 * (kR * De) +
      4 * cm + 4 * θ₃ + 4 * B + 8 * (RD * B) := by ring
  rw [e1, e2]
  nlinarith only [hX', hnT, hμn, hkσ, hkDe, hcm, hyε, hθn, hθT, hr, hRB, hRBA, hθA, hBA, hγn,
    hcst, hT4, hT4', hT24, hT14, hk4, hε, h.hε4, hA0, hAT, hB0, hBT, hT1, hn]

/-- **Room condition (r).** -/
theorem roomr {θr D De cm c₀ X : ℝ} (hθlo : 1 / (16 * kR * q ^ 2) * n ≤ θr)
    (hθhi : θr ≤ 1 / (16 * kR * q ^ 2) * n + 1)
    (hD0 : 0 ≤ D) (hD : D ≤ μ / (2 ^ 14 * T ^ 6 * kR ^ 2) * n) (hDe0 : 0 ≤ De)
    (hDe : De ≤ μ * n / 4 + 6 * T ^ 3) (hcm0 : 0 ≤ cm) (hcm : cm ≤ n / kR + 1)
    (hc₀ : n / kR - 1 ≤ c₀) (hX : X ≤ 2 * (cm * (D + De)) * 3 ^ 2 / θr) :
    (2 * (θr + 3 + (D + De) * 3) + X + 3 + 3) * q ^ 2 ≤ c₀ := by
  have hT1 := h.hT1
  have hT0 := h.T0
  have hn := h.n0
  have hk0 := h.k0
  have hq0 := h.q0
  have hq1 := h.q1'
  have hμ0 := h.hμ0
  have ha : 0 < 1 / (16 * kR * q ^ 2) * n := by positivity
  have hθ0 : 0 < θr := lt_of_lt_of_le ha hθlo
  -- `D + Δe ≤ μ n/2 + 6 T³`
  have hDμ : D ≤ μ * n / 16 := by
    refine hD.trans ?_
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : 16 ≤ 2 ^ 14 * T ^ 6 * kR ^ 2 := by
      have : 1 ≤ T ^ 6 * kR ^ 2 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1)
        (one_le_pow₀ h.hk1)
      nlinarith only [this]
    have : 0 ≤ μ * n := by positivity
    nlinarith only [‹16 ≤ 2 ^ 14 * T ^ 6 * kR ^ 2›, this]
  set E := μ * n / 2 + 6 * T ^ 3 with hE
  have hDE : D + De ≤ E := by rw [hE]; linarith
  have hE0 : 0 ≤ E := by rw [hE]; positivity
  -- the quotient
  have hX' : X ≤ 576 * q ^ 2 * E := by
    refine hX.trans ?_
    rw [div_le_iff₀ hθ0]
    have h1 : 2 * (cm * (D + De)) * 3 ^ 2 ≤ 18 * ((n / kR + 1) * E) := by
      have : cm * (D + De) ≤ (n / kR + 1) * E := mul_le_mul hcm hDE (by positivity) (by positivity)
      nlinarith only [this]
    have h2 : 18 * ((n / kR + 1) * E) ≤ 576 * q ^ 2 * E * (1 / (16 * kR * q ^ 2) * n) := by
      have e : 576 * q ^ 2 * E * (1 / (16 * kR * q ^ 2) * n) = 36 * E * (n / kR) := by
        field_simp
        ring
      rw [e]
      have hkn := h.kn
      have : 1 ≤ n / kR := by rw [le_div_iff₀ hk0]; linarith
      nlinarith only [this, hE0]
    have h3 : 576 * q ^ 2 * E * (1 / (16 * kR * q ^ 2) * n) ≤ 576 * q ^ 2 * E * θr :=
      mul_le_mul_of_nonneg_left hθlo (by positivity)
    linarith
  -- the terms
  have hθq : θr * q ^ 2 ≤ n / kR / 16 + q ^ 2 := by
    have : θr * q ^ 2 ≤ (1 / (16 * kR * q ^ 2) * n + 1) * q ^ 2 :=
      mul_le_mul_of_nonneg_right hθhi (by positivity)
    have e : (1 / (16 * kR * q ^ 2) * n + 1) * q ^ 2 = n / kR / 16 + q ^ 2 := by field_simp
    linarith
  have hq24 : q ^ 2 ≤ q ^ 4 := pow_le_pow_right₀ hq1 (by norm_num)
  have hμq := h.μq4
  have hEq : E * q ^ 4 ≤ n / kR / 2 ^ 21 + 6 * T ^ 3 * q ^ 4 := by
    rw [hE]
    have e : (μ * n / 2 + 6 * T ^ 3) * q ^ 4 = μ * q ^ 4 * n / 2 + 6 * T ^ 3 * q ^ 4 := by ring
    rw [e]
    linarith
  have hEq2 : E * q ^ 2 ≤ E * q ^ 4 := mul_le_mul_of_nonneg_left hq24 hE0
  have hcst : 2 ^ 14 * T ^ 3 * (q + 1) ^ 4 ≤ n / kR := h.csty _ 3 4 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hq4 : q ^ 4 ≤ (q + 1) ^ 4 := pow_le_pow_left₀ hq0.le (by linarith) 4
  have hq2 : q ^ 2 ≤ (q + 1) ^ 4 := hq24.trans hq4
  have hT3 : 1 ≤ T ^ 3 := one_le_pow₀ hT1
  have hTq4 : T ^ 3 * q ^ 4 ≤ T ^ 3 * (q + 1) ^ 4 := mul_le_mul_of_nonneg_left hq4 (by positivity)
  have hTq2 : q ^ 2 ≤ T ^ 3 * (q + 1) ^ 4 := le_trans hq2 (le_mul_of_one_le_left (by positivity) hT3)
  have hTq3 : T ^ 3 * q ^ 2 ≤ T ^ 3 * (q + 1) ^ 4 := mul_le_mul_of_nonneg_left hq2 (by positivity)
  have e1 : (2 * (θr + 3 + (D + De) * 3) + X + 3 + 3) * q ^ 2 =
      2 * (θr * q ^ 2) + 12 * q ^ 2 + 6 * ((D + De) * q ^ 2) + X * q ^ 2 := by ring
  rw [e1]
  have h4 : (D + De) * q ^ 2 ≤ E * q ^ 2 := mul_le_mul_of_nonneg_right hDE (by positivity)
  have h5 : X * q ^ 2 ≤ 576 * q ^ 2 * E * q ^ 2 := mul_le_mul_of_nonneg_right hX' (by positivity)
  have e2 : 576 * q ^ 2 * E * q ^ 2 = 576 * (E * q ^ 4) := by ring
  have hE2 : E * q ^ 2 ≤ n / kR / 2 ^ 21 + 6 * (T ^ 3 * q ^ 4) := by linarith
  have hone : 1 ≤ T ^ 3 * (q + 1) ^ 4 :=
    one_le_mul_of_one_le_of_one_le hT3 (one_le_pow₀ (by linarith))
  linarith [hθq, h4, h5, e2, hEq, hE2, hcst, hTq4, hTq2, hc₀, h.y0, hone]

/-- **The degree of the balancing graph.** -/
theorem deg_bound {γ₂ De Dd : ℝ} (hγ₂ : γ' ≤ γ₂) (hDe : De ≤ μ * n / 4 + 6 * T ^ 3)
    (hDd : Dd ≤ γ' * n / 12 + 16 * T ^ 3 * (q + 1)) : De + Dd ≤ γ₂ * n := by
  have hT1 := h.hT1
  have hn := h.n0
  have hμ : μ * n ≤ γ' * n / 2 ^ 20 := by
    have := mul_le_mul_of_nonneg_right h.μ1 hn.le
    have h2 : μ ≤ γ' / 2 ^ 20 := le_trans (by have := h.μkR; nlinarith only [this, h.hk1,
      h.hμ0]) le_rfl
    have := mul_le_mul_of_nonneg_right h2 hn.le
    linarith
  have hcst : 2 ^ 6 * T ^ 3 * (q + 1) ^ 1 ≤ γ' * n :=
    h.cstγ _ 3 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [pow_one] at hcst
  have hT3 : T ^ 3 ≤ T ^ 3 * (q + 1) := le_mul_of_one_le_right (by positivity) (by linarith [h.q0])
  have hγ : γ' * n ≤ γ₂ * n := mul_le_mul_of_nonneg_right hγ₂ hn.le
  have hγn : 0 ≤ γ' * n := by have := h.hγ'; positivity
  linarith

end BalConst

end BKLOT
