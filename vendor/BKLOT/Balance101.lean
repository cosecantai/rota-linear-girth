/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma101
public import BKLOT.BalArith

/-!
# Lemma 10.1 with explicit asymptotics

`BKLOT.exists_balancing` is stated with arithmetic room conditions. Here all its parameters are
chosen: for `k ≥ 8/ε` parts whose classes have `⌊n/k⌋` or `⌊n/k⌋ + 1` vertices, in which every
vertex misses at most `(1/4 - ε)(n/k + 1)` vertices of each cell of another class, and for every
`γ₂ > 0`, there is `γ₁ > 0` such that for large `n` there is a balancing graph of maximum degree at
most `γ₂ n` that balances every divisible `H` whose cell degrees differ by at most `γ₁ n`.
-/

@[expose] public section

open Finset

namespace BKLOT

open Theta

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem natCast_ceil_le {x : ℝ} (hx : 0 ≤ x) : (⌈x⌉₊ : ℝ) ≤ x + 1 :=
  (Nat.ceil_lt_add_one hx).le

theorem natCast_div_ge (n k : ℕ) (hk : 0 < k) : (n : ℝ) / k - 1 ≤ ((n / k : ℕ) : ℝ) := by
  have h1 := Nat.div_add_mod n k
  have h2 := Nat.mod_lt n hk
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  rw [div_sub_one hkR.ne', div_le_iff₀ hkR]
  have : (n : ℝ) < ((n / k : ℕ) : ℝ) * k + k := by
    have : n < n / k * k + k := by linarith
    exact_mod_cast this
  linarith


-- the bookkeeping of the parameters is a long elaboration
set_option maxHeartbeats 1000000 in
/-- **Lemma 10.1 with explicit asymptotics.** -/
theorem exists_balancing_asymp (k : ℕ) (hk : 1 ≤ k) {ε γ₂ : ℝ} (hε : 0 < ε) (hε4 : ε ≤ 1 / 4)
    (hkε : 8 / ε ≤ k) (hγ₂ : 0 < γ₂) :
    ∃ γ₁ : ℝ, 0 < γ₁ ∧ ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
      [DecidableRel G.Adj] (part : W → Fin 3) (P : ℕ → Finset W) (n : ℕ), n₀ ≤ n →
      (∀ x y, G.Adj x y → part x ≠ part y) →
      (∀ i, #(univ.filter fun w => part w = i) = n) →
      (∀ j : Fin 3, cls part univ j = (range k).biUnion fun i => cls part (P i) j) →
      (∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) →
      (∀ i < k, ∀ j, n / k ≤ #(cls part (P i) j) ∧ #(cls part (P i) j) ≤ n / k + 1) →
      (∀ i < k, ∀ x (j : Fin 3), part x ≠ j →
        (#((cls part (P i) j).filter fun w => ¬ G.Adj x w) : ℝ) ≤ (1 / 4 - ε) * ((n : ℝ) / k + 1)) →
      ∃ B : Finset (Sym2 W), B ⊆ G.edgeFinset ∧ HasTriDecomp B ∧
        (∀ x, (edeg B x : ℝ) ≤ γ₂ * n) ∧
        (∀ i < k, ∀ x ∈ P i, ∀ j j', j ≠ part x → j' ≠ part x →
          dg B x (cls part (P i) j) = dg B x (cls part (P i) j')) ∧
        ∀ H : Finset (Sym2 W), Disjoint H B →
          (∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
            dg H v (cls part univ j) = dg H v (cls part univ j')) →
          (∀ (i : Fin k) (v : W) (j j' : Fin 3), j ≠ part v → j' ≠ part v →
            (dg H v (cls part (P i) j) : ℝ) ≤ dg H v (cls part (P i) j') + γ₁ * n) →
          ∃ B' ⊆ B, HasTriDecomp (B \ B') ∧
            ∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin 3, c ≠ part v → c' ≠ part v →
              dg (H ∪ B') v (cls part (P b) c) = dg (H ∪ B') v (cls part (P b) c') := by
  classical
  obtain ⟨N, hNb⟩ := MG.exists_bound k
  have hN : ∀ I : MG k, I.Irreducible → I ≤ Ncst k N := fun I hI e => hNb I hI e
  -- the constants
  obtain ⟨K₁, hK₁⟩ : ∃ x, x = B₁ k N := ⟨_, rfl⟩
  obtain ⟨A₁, hA₁⟩ : ∃ x, x = absBound K₁ (K₁ ^ 2) := ⟨_, rfl⟩
  obtain ⟨O, hO⟩ : ∃ x, x = nOpt k := ⟨_, rfl⟩
  obtain ⟨A₂, hA₂⟩ : ∃ x, x = absBound BD (BD ^ 2) := ⟨_, rfl⟩
  obtain ⟨BD', hBD'⟩ : ∃ x, x = BD := ⟨_, rfl⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = K₁ + A₁ + O + A₂ + BD' + k + 1 := ⟨_, rfl⟩
  have c1 := Nat.cast_nonneg (α := ℝ) K₁
  have c2 := Nat.cast_nonneg (α := ℝ) A₁
  have c3 := Nat.cast_nonneg (α := ℝ) O
  have c4 := Nat.cast_nonneg (α := ℝ) A₂
  have c5 := Nat.cast_nonneg (α := ℝ) BD'
  have hT1 : 1 ≤ T := by rw [hT]; linarith
  have hK₁T : (K₁ : ℝ) ≤ T := by rw [hT]; linarith
  have hA₁T : (A₁ : ℝ) ≤ T := by rw [hT]; linarith
  have hOT : (O : ℝ) ≤ T := by rw [hT]; linarith
  have hA₂T : (A₂ : ℝ) ≤ T := by rw [hT]; linarith
  have hBDT : (BD' : ℝ) ≤ T := by rw [hT]; linarith
  have hkT : (k : ℝ) ≤ T := by rw [hT]; linarith
  obtain ⟨γ', hγ'⟩ : ∃ x : ℝ, x = min ε γ₂ := ⟨_, rfl⟩
  have hγ'0 : 0 < γ' := hγ' ▸ lt_min hε hγ₂
  have hγ'ε : γ' ≤ ε := hγ' ▸ min_le_left _ _
  have hγ'γ : γ' ≤ γ₂ := hγ' ▸ min_le_right _ _
  have hkε' : 8 ≤ (k : ℝ) * ε := by
    have := (div_le_iff₀ hε).1 hkε
    linarith
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = ⌈2 ^ 20 * T ^ 5 / γ'⌉₊ := ⟨_, rfl⟩
  have hqlo : 2 ^ 20 * T ^ 5 ≤ γ' * q := by
    have := Nat.le_ceil (2 ^ 20 * T ^ 5 / γ')
    rw [← hq, div_le_iff₀ hγ'0] at this
    linarith
  obtain ⟨μ, hμ⟩ : ∃ x : ℝ, x = 1 / (2 ^ 20 * (k : ℝ) ^ 2 * (q : ℝ) ^ 4 * T) := ⟨_, rfl⟩
  have hq0 : (0 : ℝ) < q := by
    have : (0 : ℝ) < γ' * q := lt_of_lt_of_le (by have := one_le_pow₀ (n := 5) hT1; positivity) hqlo
    exact pos_of_mul_pos_right this hγ'0.le
  have hT0 : 0 < T := by linarith
  have hμ0 : 0 < μ := by rw [hμ]; positivity
  have hμe : μ * (2 ^ 20 * (k : ℝ) ^ 2 * (q : ℝ) ^ 4 * T) = 1 := by rw [hμ]; field_simp
  refine ⟨μ / (2 ^ 14 * T ^ 6 * (k : ℝ) ^ 2), by positivity,
    ⌈2 ^ 40 * T ^ 8 * ((q : ℝ) + 1) ^ 6 / (γ' * μ)⌉₊,
    fun W _ _ G _ part P n hn hG3 hpart hcover hdisjP hsize hnon => ?_⟩
  have hnBig : 2 ^ 40 * T ^ 8 * ((q : ℝ) + 1) ^ 6 ≤ γ' * μ * n := by
    have h1 := Nat.le_ceil (2 ^ 40 * T ^ 8 * ((q : ℝ) + 1) ^ 6 / (γ' * μ))
    have h2 : ((⌈2 ^ 40 * T ^ 8 * ((q : ℝ) + 1) ^ 6 / (γ' * μ)⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    have h3 := h1.trans h2
    rw [div_le_iff₀ (by positivity)] at h3
    linarith
  have hc : BalConst T k ε γ' q μ n := ⟨hT1, hk1, hkT, hγ'0, hγ'ε, hε4, hkε', hqlo, hμ0, hμe, hnBig⟩
  have hn0 := hc.n0
  have hkpos : 0 < k := hk
  have hk0R : (0 : ℝ) < k := by linarith
  -- the parameters
  obtain ⟨c₀, hc₀def⟩ : ∃ x : ℕ, x = n / k := ⟨_, rfl⟩
  obtain ⟨cm, hcmdef⟩ : ∃ x : ℕ, x = n / k + 1 := ⟨_, rfl⟩
  obtain ⟨σ, hσdef⟩ : ∃ x : ℕ, x = ⌊(1 / 4 - ε) * ((n : ℝ) / k + 1)⌋₊ := ⟨_, rfl⟩
  obtain ⟨θ₁, hθ₁def⟩ : ∃ x : ℕ, x = ⌈μ / (16 * T ^ 2) * n⌉₊ := ⟨_, rfl⟩
  obtain ⟨θ₃, hθ₃def⟩ : ∃ x : ℕ, x = ⌈γ' / (64 * T) * n⌉₊ := ⟨_, rfl⟩
  obtain ⟨θr, hθrdef⟩ : ∃ x : ℕ, x = ⌈1 / (16 * (k : ℝ) * (q : ℝ) ^ 2) * n⌉₊ := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ x : ℕ, x = ⌊μ / (2 ^ 14 * T ^ 6 * (k : ℝ) ^ 2) * n⌋₊ := ⟨_, rfl⟩
  obtain ⟨ℓ, hℓdef⟩ : ∃ x : ℕ, x = 9 * k ^ 2 * (3 * (D * cm)) := ⟨_, rfl⟩
  obtain ⟨RD, hRD⟩ : ∃ x : ℕ, x = rookDeg k cm q := ⟨_, rfl⟩
  have hnk0 : (0 : ℝ) ≤ (n : ℝ) / k := by positivity
  have hc₀R : (n : ℝ) / k - 1 ≤ (c₀ : ℝ) := hc₀def ▸ natCast_div_ge n k hkpos
  have hcmR : (cm : ℝ) ≤ (n : ℝ) / k + 1 := by
    rw [hcmdef]; push_cast
    have : ((n / k : ℕ) : ℝ) ≤ (n : ℝ) / k := Nat.cast_div_le
    linarith
  have hσR : (σ : ℝ) ≤ (1 / 4 - ε) * ((n : ℝ) / k + 1) :=
    hσdef ▸ Nat.floor_le (mul_nonneg (by linarith) (by positivity))
  have hθ₁lo : μ / (16 * T ^ 2) * n ≤ θ₁ := hθ₁def ▸ Nat.le_ceil _
  have hθ₁hi : (θ₁ : ℝ) ≤ μ / (16 * T ^ 2) * n + 1 := hθ₁def ▸ natCast_ceil_le (by positivity)
  have hθ₃lo : γ' / (64 * T) * n ≤ θ₃ := hθ₃def ▸ Nat.le_ceil _
  have hθ₃hi : (θ₃ : ℝ) ≤ γ' / (64 * T) * n + 1 := hθ₃def ▸ natCast_ceil_le (by positivity)
  have hθrlo : 1 / (16 * (k : ℝ) * (q : ℝ) ^ 2) * n ≤ θr := hθrdef ▸ Nat.le_ceil _
  have hθrhi : (θr : ℝ) ≤ 1 / (16 * (k : ℝ) * (q : ℝ) ^ 2) * n + 1 :=
    hθrdef ▸ natCast_ceil_le (by positivity)
  have hDR : (D : ℝ) ≤ μ / (2 ^ 14 * T ^ 6 * (k : ℝ) ^ 2) * n := hDdef ▸ Nat.floor_le (by positivity)
  have hθ₁0 : 0 < θ₁ := by
    have : (0 : ℝ) < θ₁ := lt_of_lt_of_le (by positivity) hθ₁lo
    exact_mod_cast this
  have hθ₃0 : 0 < θ₃ := by
    have : (0 : ℝ) < θ₃ := lt_of_lt_of_le (by positivity) hθ₃lo
    exact_mod_cast this
  have hθr0 : 0 < θr := by
    have : (0 : ℝ) < θr := lt_of_lt_of_le (by positivity) hθrlo
    exact_mod_cast this
  have hq0' : 0 < q := by exact_mod_cast hq0
  have hℓR : (ℓ : ℝ) ≤ 27 * (k : ℝ) ^ 2 * (μ / (2 ^ 14 * T ^ 6 * (k : ℝ) ^ 2) * n) *
      ((n : ℝ) / k + 1) := by
    rw [hℓdef]; push_cast
    have h1 : (D : ℝ) * cm ≤ μ / (2 ^ 14 * T ^ 6 * (k : ℝ) ^ 2) * n * ((n : ℝ) / k + 1) :=
      mul_le_mul hDR hcmR (Nat.cast_nonneg _) (by positivity)
    have h2 : (0 : ℝ) ≤ (k : ℝ) ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left h1 h2
    linarith
  have hRDR : (RD : ℝ) ≤ γ' * n / (2 ^ 18 * T ^ 5) + k * ((q : ℝ) + 1) := by
    rw [hRD, rookDeg]
    push_cast
    have h1 : ((cm / q : ℕ) : ℝ) ≤ (cm : ℝ) / q := Nat.cast_div_le
    have h2 : (cm : ℝ) / q ≤ ((n : ℝ) / k + 1) / q := div_le_div_of_nonneg_right hcmR hq0.le
    have h3 : (k : ℝ) * (2 * (((n : ℝ) / k + 1) / q)) ≤ γ' * n / (2 ^ 18 * T ^ 5) := by
      have e : (k : ℝ) * (2 * (((n : ℝ) / k + 1) / q)) = 2 * (n + k) / q := by field_simp
      rw [e, div_le_div_iff₀ hq0 (by positivity)]
      have hkn := hc.kn
      have : 2 * ((n : ℝ) + k) ≤ 4 * n := by linarith
      have h4 : 0 ≤ (n : ℝ) := hn0.le
      have p1 : 2 * ((n : ℝ) + k) * (2 ^ 18 * T ^ 5) ≤ 4 * n * (2 ^ 18 * T ^ 5) :=
        mul_le_mul_of_nonneg_right this (by positivity)
      have p2 : 2 ^ 20 * T ^ 5 * n ≤ γ' * q * n := mul_le_mul_of_nonneg_right hqlo h4
      linarith
    have h4 : (k : ℝ) * (2 * ((cm : ℝ) / q)) ≤ (k : ℝ) * (2 * (((n : ℝ) / k + 1) / q)) := by
      have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul_of_nonneg_left this hk0R.le
    have h5 : (k : ℝ) * (2 * ((cm / q : ℕ) : ℝ)) ≤ (k : ℝ) * (2 * ((cm : ℝ) / q)) := by
      have := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 2)
      exact mul_le_mul_of_nonneg_left this hk0R.le
    have e2 : (k : ℝ) * (2 * ((cm / q : ℕ) : ℝ) + q + 1) =
        (k : ℝ) * (2 * ((cm / q : ℕ) : ℝ)) + k * ((q : ℝ) + 1) := by ring
    rw [e2]
    linarith
  have hRD0 : (0 : ℝ) ≤ RD := Nat.cast_nonneg _
  -- `Δe` and `Δd`
  have hDe : (Δe k N θ₁ θ₁ : ℝ) ≤ μ * n / 4 + 6 * T ^ 3 := by
    have e : (Δe k N θ₁ θ₁ : ℝ) = ((θ₁ : ℝ) + K₁) + ((θ₁ : ℝ) + A₁ + O * ((θ₁ : ℝ) + K₁) * A₁) := by
      rw [Δe, ← hK₁, ← hA₁, ← hO]; push_cast; ring
    rw [e]
    exact hc.De_bound c1 hK₁T c2 hA₁T c3 hOT (Nat.cast_nonneg _) hθ₁hi
  have hDd : (Δd k cm q θ₃ θ₃ : ℝ) ≤ γ' * n / 12 + 16 * T ^ 3 * ((q : ℝ) + 1) := by
    have e : (Δd k cm q θ₃ θ₃ : ℝ) = ((θ₃ : ℝ) + BD' + 2 * RD * BD') +
        ((θ₃ : ℝ) + A₂ + 2 * ((θ₃ : ℝ) + BD' + 2 * RD * BD') * A₂) := by
      rw [Δd, ← hA₂, ← hRD, ← hBD']; push_cast; ring
    rw [e]
    exact hc.Dd_bound c5 hBDT c4 hA₂T (Nat.cast_nonneg _) hθ₃hi hRD0 hRDR
  -- the room conditions
  have hroom₁ : 2 * (θ₁ + K₁ + 0 * K₁) + 2 * ℓ * K₁ ^ 2 / θ₁ + K₁ < c₀ - 2 * (σ + 1) := by
    have h1 := hc.room1 (X := ((2 * ℓ * K₁ ^ 2 / θ₁ : ℕ) : ℝ)) c1 hK₁T hθ₁lo hθ₁hi hσR hc₀R
      (Nat.cast_nonneg _) hℓR (by
        refine Nat.cast_div_le.trans (le_of_eq ?_)
        push_cast; ring)
    have h2 : ((2 * (θ₁ + K₁ + 0 * K₁) + 2 * ℓ * K₁ ^ 2 / θ₁ + K₁ + 2 * (σ + 1) : ℕ) : ℝ) <
        (c₀ : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 h2
    omega
  have hroom₂ : 4 * (θ₁ + A₁ + O * (θ₁ + K₁ + 0 * K₁) * A₁) + 2 * (ℓ * O) * A₁ ^ 2 / θ₁ + A₁ <
      n - 4 * (k * σ + cm + (θ₁ + K₁ + 0 * K₁)) - 4 - K₁ := by
    have h1 := hc.room2 (X := ((2 * (ℓ * O) * A₁ ^ 2 / θ₁ : ℕ) : ℝ)) c1 hK₁T c2 hA₁T c3 hOT
      hθ₁lo hθ₁hi hσR hcmR (Nat.cast_nonneg _) hℓR (by
        refine Nat.cast_div_le.trans (le_of_eq ?_)
        push_cast; ring)
    have h2 : ((4 * (θ₁ + A₁ + O * (θ₁ + K₁ + 0 * K₁) * A₁) + 2 * (ℓ * O) * A₁ ^ 2 / θ₁ + A₁ +
        4 * (k * σ + cm + (θ₁ + K₁ + 0 * K₁)) + 4 + K₁ : ℕ) : ℝ) < (n : ℝ) := by
      push_cast; linarith
    have := Nat.cast_lt.1 h2
    omega
  have hroom₃ : 2 * (θ₃ + BD' + 2 * RD * BD') + 2 * (3 * n * RD) * BD' ^ 2 / θ₃ + BD' <
      c₀ - 2 * (σ + Δe k N θ₁ θ₁ + 1) := by
    have h1 := hc.room3 (X := ((2 * (3 * n * RD) * BD' ^ 2 / θ₃ : ℕ) : ℝ)) c5 hBDT hθ₃lo hθ₃hi
      hRD0 hRDR hσR hc₀R hDe (by
        refine Nat.cast_div_le.trans (le_of_eq ?_)
        push_cast; ring)
    have h2 : ((2 * (θ₃ + BD' + 2 * RD * BD') + 2 * (3 * n * RD) * BD' ^ 2 / θ₃ + BD' +
        2 * (σ + Δe k N θ₁ θ₁ + 1) : ℕ) : ℝ) < (c₀ : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 h2
    omega
  have hroom₄ : 4 * (θ₃ + A₂ + 2 * (θ₃ + BD' + 2 * RD * BD') * A₂) +
      2 * (3 * n * RD * 2) * A₂ ^ 2 / θ₃ + A₂ <
      n - 4 * (k * (σ + Δe k N θ₁ θ₁) + cm + (θ₃ + BD' + 2 * RD * BD')) - 4 - BD' := by
    have h1 := hc.room4 (X := ((2 * (3 * n * RD * 2) * A₂ ^ 2 / θ₃ : ℕ) : ℝ)) c4 hA₂T c5 hBDT
      hθ₃lo hθ₃hi hRD0 hRDR hσR hcmR hDe (Nat.cast_nonneg _) (by
        refine Nat.cast_div_le.trans (le_of_eq ?_)
        push_cast; ring)
    have h2 : ((4 * (θ₃ + A₂ + 2 * (θ₃ + BD' + 2 * RD * BD') * A₂) +
        2 * (3 * n * RD * 2) * A₂ ^ 2 / θ₃ + A₂ +
        4 * (k * (σ + Δe k N θ₁ θ₁) + cm + (θ₃ + BD' + 2 * RD * BD')) + 4 + BD' : ℕ) : ℝ) <
        (n : ℝ) := by push_cast; linarith
    have := Nat.cast_lt.1 h2
    omega
  have hroomr : 2 * (θr + 3 + (D + Δe k N θ₁ θ₁) * 3) +
      2 * (cm * (D + Δe k N θ₁ θ₁)) * 3 ^ 2 / θr + 3 < c₀ / q ^ 2 - 2 := by
    have hq2 : 0 < q ^ 2 := by positivity
    suffices h : (2 * (θr + 3 + (D + Δe k N θ₁ θ₁) * 3) +
        2 * (cm * (D + Δe k N θ₁ θ₁)) * 3 ^ 2 / θr + 3 + 3) * q ^ 2 ≤ c₀ by
      have := (Nat.le_div_iff_mul_le hq2).2 h
      omega
    have h1 := hc.roomr (X := ((2 * (cm * (D + Δe k N θ₁ θ₁)) * 3 ^ 2 / θr : ℕ) : ℝ)) hθrlo hθrhi
      (Nat.cast_nonneg _) hDR (Nat.cast_nonneg _) hDe (Nat.cast_nonneg _) hcmR hc₀R (by
        refine Nat.cast_div_le.trans (le_of_eq ?_)
        push_cast; ring)
    have h2 : (((2 * (θr + 3 + (D + Δe k N θ₁ θ₁) * 3) +
        2 * (cm * (D + Δe k N θ₁ θ₁)) * 3 ^ 2 / θr + 3 + 3) * q ^ 2 : ℕ) : ℝ) ≤ (c₀ : ℝ) := by
      push_cast; linarith
    exact_mod_cast h2
  -- applying Lemma 10.1
  have hne : (univ.filter fun w => part w = 0).Nonempty := by
    rw [← card_pos, hpart]
    exact_mod_cast hn0
  obtain ⟨w₀, -⟩ := hne
  subst hRD hA₁ hK₁ hO hA₂ hBD'
  obtain ⟨B, hBG, hBdec, hBdeg, hBloc, hBbal⟩ := exists_balancing G part P (k := k) (n := n)
    (N := N) (ℓ := ℓ) (θ₁ := θ₁) (θ₂ := θ₁) (θ₃ := θ₃) (θ₄ := θ₃) (θr := θr) (q := q) (σ := σ)
    (c₀ := c₀) (cm := cm) (D := D) w₀ hG3 hpart hcover hdisjP hN
    (fun x v hv => hσdef ▸ Nat.le_floor (hnon v.1 v.1.isLt x v.2 hv))
    (fun v => hc₀def ▸ (hsize v.1 v.1.isLt v.2).1)
    (fun v => hcmdef ▸ (hsize v.1 v.1.isLt v.2).2)
    hq0' hθ₁0 hθ₁0 hθ₃0 hθ₃0 hθr0 hroom₁ hroom₂ hroom₃ hroom₄ hroomr (le_of_eq hℓdef.symm)
  refine ⟨B, hBG, hBdec, fun x => ?_, hBloc, fun H hHB hHdiv hHP2 => hBbal H hHB hHdiv ?_⟩
  · have h1 : (edeg B x : ℝ) ≤ Δe k N θ₁ θ₁ + Δd k cm q θ₃ θ₃ := by exact_mod_cast hBdeg x
    have := hc.deg_bound hγ'γ hDe hDd
    linarith
  · intro i v j j' hj hj'
    have h := hHP2 i v j j' hj hj'
    by_cases hle : dg H v (cls part (P i) j) ≤ dg H v (cls part (P i) j')
    · omega
    · have hk' : ((dg H v (cls part (P i) j) - dg H v (cls part (P i) j') : ℕ) : ℝ) ≤
          μ / (2 ^ 14 * T ^ 6 * (k : ℝ) ^ 2) * n := by
        rw [Nat.cast_sub (by omega)]; linarith
      have := Nat.le_floor hk'
      rw [← hDdef] at this
      omega

end BKLOT
