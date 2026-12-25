/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma112
public import BKLOT.FinalAbs
public import BKLOT.BridgeDecomp
public import BKLOT.Cor75Exists

/-!
# Theorem 1.1 and Corollary 1.6 of BKLOT for triangles

If `δ̂*_{K₃} ≤ δ` and `3/4 ≤ δ`, then for every `ε > 0` every large `K₃`-divisible tripartite
graph with parts of size `n` and minimum partite degree at least `(δ + ε) n` has a triangle
decomposition (`BKLOT.cor16_of_fracThresholdLE`). With the bound of Allsop, Bowtell, Lesgourgues
and Petrova this gives the unconditional `BKLOT.cor16_ablp` with `δ = 0.769 - 1/20000`.

The proof follows §11: a partition sequence with reserves (Corollary 7.5), absorbers for every
balanced edge set inside the parts of the last level (Lemma 6.6), the iteration of Lemma 11.1
along the partition sequence (Lemma 11.2), and absorption of what is left.

The hypothesis `3/4 ≤ δ` is implied by `δ̂*_{K₃} ≤ δ` (it is known that `δ̂*_{K₃} ≥ 3/4`), but
this lower bound is not formalized here; it holds for the unconditional bound.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type} [Fintype W] [DecidableEq W] {part : W → Fin 3} {G : SimpleGraph W}
  [DecidableRel G.Adj] {n k ℓ : ℕ} {α ε ρ γ : ℝ} {Pt : ℕ → ℕ → Finset W}
  {R : ℕ → Finset (Sym2 W)}

/-- The class sizes of the parts of level `q` are `n / k^q ± 2`. -/
theorem Cor75Hyp.size_bounds
    (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε) (ρ := ρ) (γ := γ) Pt R)
    (h0 : Pt 0 0 = univ) :
    ∀ q ≤ ℓ, ∀ t < k ^ q, ∀ N, (∀ j, #(cls part (Pt q t) j) = N) →
      (n : ℝ) / k ^ q - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2 := by
  have hk0 := h.k_pos
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast h.hk
  intro q
  induction q with
  | zero =>
    intro _ t ht N hN
    have ht0 : t = 0 := by simpa using ht
    subst ht0
    have : N = n := by rw [← hN 0, h0, h.hn 0]
    subst this
    simp
  | succ q ih =>
    intro hq t ht N hN
    have ht' : t / k < k ^ q := by
      rw [Nat.div_lt_iff_lt_mul hk0]
      calc t < k ^ (q + 1) := ht
        _ = k ^ q * k := pow_succ k q
    obtain ⟨N', hN', -⟩ := h.hsize q (by omega) (t / k) ht'
    obtain ⟨hlo, hhi⟩ := ih (by omega) (t / k) ht' N' hN'
    have hc := h.child_size (by omega : q < ℓ) ht' hN' (Nat.mod_lt t hk0) 0
    rw [Nat.div_add_mod, hN 0] at hc
    have hkR : (0 : ℝ) < k := by linarith
    have hc1 : (N' : ℝ) / k - 1 ≤ N := le_trans (natCast_div_ge N' k hk0) (by exact_mod_cast hc.1)
    have hc2 : (N : ℝ) ≤ N' / k + 1 := by
      have h1 : (N : ℝ) ≤ ((N' / k : ℕ) : ℝ) + 1 := by exact_mod_cast hc.2
      have h2 : ((N' / k : ℕ) : ℝ) ≤ N' / k := Nat.cast_div_le
      linarith
    have hpow : (n : ℝ) / k ^ (q + 1) = (n : ℝ) / k ^ q / k := by rw [pow_succ, div_div]
    rw [hpow]
    have h2k : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one hkR]; linarith
    constructor
    · have : ((n : ℝ) / k ^ q - 2) / k ≤ N' / k := div_le_div_of_nonneg_right hlo hkR.le
      have e : ((n : ℝ) / k ^ q - 2) / k = (n : ℝ) / k ^ q / k - 2 / k := by ring
      linarith
    · have : (N' : ℝ) / k ≤ ((n : ℝ) / k ^ q + 2) / k := div_le_div_of_nonneg_right hhi hkR.le
      have e : ((n : ℝ) / k ^ q + 2) / k = (n : ℝ) / k ^ q / k + 2 / k := by ring
      linarith

/-- The non-neighbours of `x` in a class, in the graph of crossing edges of level `1` minus
`R₁`. -/
theorem Cor75Hyp.nonnbr_cross
    (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε) (ρ := ρ) (γ := γ) Pt R)
    (h0 : Pt 0 0 = univ) (hℓ : 1 ≤ ℓ) (x : W) (i : Fin 3) (hi : i ≠ part x) :
    (#(univ.filter fun w => part w = i ∧
        ¬ (graphOf (crossE Pt k 1 G.edgeFinset \ R 1)).Adj x w) : ℝ) ≤
      (n - #((cls part univ i).filter (G.Adj x))) + (n / k + 2) + (ρ + α) * n := by
  classical
  have hk0 := h.k_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hcov1 : ∀ v, ∃ r < k, v ∈ Pt 1 r := fun v => by
    obtain ⟨r, hr, hv⟩ := (h.hlev 1 hℓ).2 v
    exact ⟨r, by simpa using hr, hv⟩
  have hdisj1 : ∀ r < k, ∀ r' < k, r ≠ r' → Disjoint (Pt 1 r) (Pt 1 r') := fun r hr r' hr' hrr =>
    (h.hlev 1 hℓ).1 r (by simpa using hr) r' (by simpa using hr') hrr
  obtain ⟨tx, htx, hxt⟩ := hcov1 x
  -- the three kinds of non-neighbours
  have hsub : (univ.filter fun w => part w = i ∧
      ¬ (graphOf (crossE Pt k 1 G.edgeFinset \ R 1)).Adj x w) ⊆
      ((cls part univ i).filter fun w => ¬ G.Adj x w) ∪ cls part (Pt 1 tx) i ∪
        nbIn (R 1) x (cls part univ i) := by
    intro w hw
    obtain ⟨hwi, hna⟩ := mem_filter.1 hw |>.2
    have hwc : w ∈ cls part univ i := mem_filter.2 ⟨mem_univ _, hwi⟩
    by_cases hG : G.Adj x w
    · by_cases hR : s(x, w) ∈ R 1
      · exact mem_union_right _ (mem_nbIn.2 ⟨hwc, hR⟩)
      · -- `x, w` lie in the same part of level `1`
        have hxw : x ≠ w := fun h' => hi (by rw [← hwi, h'])
        by_cases hX : s(x, w) ∈ crossE Pt k 1 G.edgeFinset
        · exact absurd (graphOf_adj.2 ⟨mem_sdiff.2 ⟨hX, hR⟩, hxw⟩) hna
        · have hGe : s(x, w) ∈ G.edgeFinset := by
            rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; exact hG
          have : ∃ t < k ^ 1, ∀ v ∈ s(x, w), v ∈ Pt 1 t := by
            by_contra hcon
            push Not at hcon
            exact hX (mem_filter.2 ⟨hGe, fun t ht hall => by
              obtain ⟨v, hv, hvn⟩ := hcon t ht
              exact hvn (hall v hv)⟩)
          obtain ⟨t, ht, hall⟩ := this
          have := h.part_unique hℓ ht (by simpa using htx) (hall x (Sym2.mem_mk_left _ _)) hxt
          subst this
          exact mem_union_left _ (mem_union_right _ (mem_filter.2
            ⟨hall w (Sym2.mem_mk_right _ _), hwi⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hwc, hG⟩))
  have h1 := card_le_card hsub
  have h2 := card_union_le (((cls part univ i).filter fun w => ¬ G.Adj x w) ∪
    cls part (Pt 1 tx) i) (nbIn (R 1) x (cls part univ i))
  have h3 := card_union_le ((cls part univ i).filter fun w => ¬ G.Adj x w) (cls part (Pt 1 tx) i)
  -- the non-neighbours in `G`
  have h4 : #((cls part univ i).filter fun w => ¬ G.Adj x w) +
      #((cls part univ i).filter (G.Adj x)) = n := by
    rw [add_comm, card_filter_add_card_filter_not, h.hn i]
  -- the own part
  have h5 : (#(cls part (Pt 1 tx) i) : ℝ) ≤ n / k + 2 := by
    obtain ⟨N, hN, -⟩ := h.hsize 1 hℓ tx (by simpa using htx)
    have := (h.size_bounds h0 1 hℓ tx (by simpa using htx) N hN).2
    rw [hN i]
    simpa using this
  -- the reserve
  have h6 : (dg (R 1) x (cls part univ i) : ℝ) ≤ (ρ + α) * n := by
    rw [dg_cls_univ_sum part hcov1 hdisj1]
    push_cast
    have hx0 : x ∈ Pt 0 0 := by rw [h0]; exact mem_univ _
    have hb : ∀ r ∈ range k, (dg (R 1) x (cls part (Pt 1 r) i) : ℝ) ≤
        (ρ + α) * #(cls part (Pt 1 r) i) := by
      intro r hr
      have := cor75_i h (q := 0) (by omega) (i := 0) (by simp) hx0 (mem_range.1 hr) i
      simp only [mul_zero, zero_add, zero_add] at this
      have h7 : (dg (crossE Pt k 1 G.edgeFinset) x (cls part (Pt 1 r) i) : ℝ) ≤
          #(cls part (Pt 1 r) i) := by exact_mod_cast dg_le_card _ _ _
      have := h.hρ0
      nlinarith
    have hsum : ∑ r ∈ range k, (#(cls part (Pt 1 r) i) : ℝ) = n := by
      have := card_cls_univ_sum part hcov1 hdisj1 i
      rw [h.hn i] at this
      exact_mod_cast this.symm
    calc ∑ r ∈ range k, (dg (R 1) x (cls part (Pt 1 r) i) : ℝ)
        ≤ ∑ r ∈ range k, (ρ + α) * (#(cls part (Pt 1 r) i) : ℝ) := sum_le_sum hb
      _ = (ρ + α) * n := by rw [← mul_sum, hsum]
  have h8 : (#(univ.filter fun w => part w = i ∧
      ¬ (graphOf (crossE Pt k 1 G.edgeFinset \ R 1)).Adj x w) : ℝ) ≤
      #((cls part univ i).filter fun w => ¬ G.Adj x w) + #(cls part (Pt 1 tx) i) +
        dg (R 1) x (cls part univ i) := by
    unfold dg; exact_mod_cast (by omega)
  have h9 : (#((cls part univ i).filter fun w => ¬ G.Adj x w) : ℝ) =
      n - #((cls part univ i).filter (G.Adj x)) := by
    have : ((#((cls part univ i).filter fun w => ¬ G.Adj x w) +
      #((cls part univ i).filter (G.Adj x)) : ℕ) : ℝ) = n := by exact_mod_cast h4
    push_cast at this; linarith
  linarith

-- the choice of the constants is a long elaboration
set_option maxHeartbeats 3200000 in
/-- **Corollary 1.6 for triangles**, from a bound on the fractional decomposition threshold. -/
theorem cor16_of_fracThresholdLE {δ : ℝ} (hfrac : FracThresholdLE δ) (hδ : 3 / 4 ≤ δ) :
    Cor16 δ := by
  intro ε hε
  by_cases hδε1 : 1 < δ + ε
  · -- the degree condition cannot hold
    refine ⟨1, fun W _ _ G _ part n hn hDD => ?_⟩
    exfalso
    obtain ⟨-, -, hcls, hmin⟩ := hDD
    have hne : (univ.filter fun v => part v = 0).Nonempty := by
      rw [← card_pos, hcls 0]; omega
    obtain ⟨v, hv⟩ := hne
    have hpv : part v = 0 := (mem_filter.1 hv).2
    have h1 := hmin v 1 (by rw [hpv]; decide)
    have h2 : #(univ.filter fun u => part u = 1 ∧ G.Adj v u) ≤ n := by
      rw [← hcls 1]
      exact card_le_card fun u hu => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hu).2.1⟩
    have h3 : (δ + ε) * n ≤ n := h1.trans (by exact_mod_cast h2)
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith
  push Not at hδε1
  -- the constants
  obtain ⟨ε₁, hε₁⟩ : ∃ x : ℝ, x = min ε (1 / 4) := ⟨_, rfl⟩
  have hε₁0 : 0 < ε₁ := by rw [hε₁]; exact lt_min hε (by norm_num)
  have hε₁ε : ε₁ ≤ ε := by rw [hε₁]; exact min_le_left _ _
  have hε₁4 : ε₁ ≤ 1 / 4 := by rw [hε₁]; exact min_le_right _ _
  have hδε₁ : δ + ε₁ ≤ 1 := by linarith
  obtain ⟨k, hkdef⟩ : ∃ x : ℕ, x = ⌈256 / ε₁⌉₊ + 16 := ⟨_, rfl⟩
  have hk : 256 / ε₁ ≤ (k : ℝ) := by
    rw [hkdef]; push_cast; linarith [Nat.le_ceil (256 / ε₁)]
  have hk16 : 16 ≤ k := by rw [hkdef]; omega
  have hk0 : 0 < k := by omega
  have hkR : (16 : ℝ) ≤ k := by exact_mod_cast hk16
  obtain ⟨ρ, hρdef⟩ : ∃ x : ℝ, x = ε₁ / (2 ^ 40 * (k : ℝ) ^ 2) := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρdef]; positivity
  have hρ32 : ρ ≤ 1 / 32 := by
    rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith)
    nlinarith
  obtain ⟨α₀, hα₀, M₀, h112⟩ := lemma112 hfrac hδ hε₁0 hε₁4 hδε₁ hk hρ0 (le_of_eq hρdef)
  obtain ⟨α, hαdef⟩ : ∃ x : ℝ, x = min α₀ (ρ / 128) / 2 := ⟨_, rfl⟩
  have hα0 : 0 < α := by rw [hαdef]; have := lt_min hα₀ (by positivity : 0 < ρ / 128); positivity
  have hαα₀ : α ≤ α₀ := by
    have := min_le_left α₀ (ρ / 128); rw [hαdef]; linarith
  have hαρ : α ≤ ρ / 128 := by
    have := min_le_right α₀ (ρ / 128); rw [hαdef]; linarith
  have hαε : α ≤ ε₁ := by
    have : ρ / 128 ≤ ε₁ := by
      rw [hρdef]
      have : (1 : ℝ) ≤ 2 ^ 40 * (k : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith)
        nlinarith
      have h1 : ε₁ / (2 ^ 40 * (k : ℝ) ^ 2) ≤ ε₁ := div_le_self hε₁0.le this
      linarith
    linarith
  -- the size of the parts of the last level
  obtain ⟨Mbig, hMbig⟩ : ∃ x : ℕ, x = ⌈2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4 + (600 * 16 ^ 5 *
    ((k : ℝ) + 1) / (α / (12 * k)) ^ 10 + 2) + (2 * (k : ℝ) + 128 / α + 2) + M₀ + 4⌉₊ := ⟨_, rfl⟩
  have hMbigR : 2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4 + (600 * 16 ^ 5 * ((k : ℝ) + 1) /
      (α / (12 * k)) ^ 10 + 2) + (2 * (k : ℝ) + 128 / α + 2) + M₀ + 4 ≤ Mbig := by
    rw [hMbig]; exact Nat.le_ceil _
  have ht1 : 0 ≤ 2 ^ 25 * (k : ℝ) ^ 6 / α ^ 4 := by positivity
  have ht2 : 0 ≤ 600 * 16 ^ 5 * ((k : ℝ) + 1) / (α / (12 * k)) ^ 10 := by positivity
  have ht3 : 0 ≤ 128 / α := by positivity
  have hM0 : (0 : ℝ) ≤ M₀ := Nat.cast_nonneg _
  have hMpos : 0 < Mbig := by
    have : (0 : ℝ) < Mbig := by linarith
    exact_mod_cast this
  obtain ⟨B₀, hB₀⟩ : ∃ x : ℕ, x = 3 * (k * Mbig + k + 2) := ⟨_, rfl⟩
  obtain ⟨aB, haB⟩ : ∃ x : ℕ, x = absBound B₀ (B₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨P2, hP2⟩ : ∃ x : ℕ, x = 2 ^ (B₀ ^ 2) := ⟨_, rfl⟩
  obtain ⟨θ, hθ⟩ : ∃ x : ℕ, x = ⌈16 * (P2 : ℝ) * aB ^ 2 / (ε₁ * Mbig)⌉₊ + 1 := ⟨_, rfl⟩
  obtain ⟨Cabs, hCabs⟩ : ∃ x : ℕ, x = θ + aB + P2 * aB := ⟨_, rfl⟩
  obtain ⟨N₀, hN₀⟩ : ∃ x : ℕ, x = ⌈(k : ℝ) * Mbig + 64 * k * Cabs / ε₁ +
    (4 * Cabs + aB + B₀ + 8) / ε₁ + 2 ^ 12 / ε₁⌉₊ + 1 := ⟨_, rfl⟩
  refine ⟨N₀, fun W _ _ G _ part n hn hDD => ?_⟩
  classical
  obtain ⟨hG3, hdivK, hcls, hmin⟩ := hDD
  have hnR : (k : ℝ) * Mbig + 64 * k * Cabs / ε₁ + (4 * Cabs + aB + B₀ + 8) / ε₁ + 2 ^ 12 / ε₁
      < n := by
    have h1 := Nat.le_ceil ((k : ℝ) * Mbig + 64 * k * Cabs / ε₁ + (4 * Cabs + aB + B₀ + 8) / ε₁ +
      2 ^ 12 / ε₁)
    have h2 : ((N₀ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    rw [hN₀] at h2; push_cast at h2
    linarith
  have hq1 : 0 ≤ 64 * (k : ℝ) * Cabs / ε₁ := by positivity
  have hq2 : 0 ≤ (4 * (Cabs : ℝ) + aB + B₀ + 8) / ε₁ := by positivity
  have hq3 : 0 ≤ (2 : ℝ) ^ 12 / ε₁ := by positivity
  have hn0R : (0 : ℝ) < n := by
    have : (0 : ℝ) < (k : ℝ) * Mbig := by
      have : (0 : ℝ) < Mbig := by exact_mod_cast hMpos
      positivity
    linarith
  have hn0 : 0 < n := by exact_mod_cast hn0R
  -- the hypotheses in the form of Corollary 7.5
  have hclsU : ∀ j, #(cls part univ j) = n := hcls
  have hdegG : ∀ v (j : Fin 3), j ≠ part v →
      (δ + ε) * n ≤ #((cls part univ j).filter (G.Adj v)) := by
    intro v j hj
    have := hmin v j hj
    have e : (univ.filter fun u => part u = j ∧ G.Adj v u) = (cls part univ j).filter (G.Adj v) := by
      ext u; simp [cls]
    rw [← e]; exact this
  have hdivG : ∀ v (j j' : Fin 3), j ≠ part v → j' ≠ part v →
      #((cls part univ j).filter (G.Adj v)) = #((cls part univ j').filter (G.Adj v)) := by
    intro v j j' hj hj'
    have e : ∀ c : Fin 3, #((cls part univ c).filter (G.Adj v)) = ABLP.degTo G part v c := by
      intro c
      unfold ABLP.degTo
      congr 1
      ext u; simp [cls, and_comm]
    rw [e, e]
    have hK := hdivK v
    have hcases : ∀ c : Fin 3, c ≠ part v → c = part v + 1 ∨ c = part v - 1 := by
      intro c hc
      generalize part v = a at hc ⊢
      revert a c; decide
    rcases hcases j hj with rfl | rfl <;> rcases hcases j' hj' with rfl | rfl
    · rfl
    · exact hK
    · exact hK.symm
    · rfl
  have hdeg34 : ∀ v (j : Fin 3), j ≠ part v →
      (3 / 4 + ε₁) * n ≤ #((cls part univ j).filter (G.Adj v)) := by
    intro v j hj
    have := hdegG v j hj
    have p : (3 / 4 + ε₁) * (n : ℝ) ≤ (δ + ε) * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  -- the number of levels
  set ℓ : ℕ := Nat.log k (n / Mbig) with hℓdef
  have hk1 : 1 < k := by omega
  have hnM : 1 ≤ n / Mbig := by
    rw [Nat.le_div_iff_mul_le hMpos, one_mul]
    have : (Mbig : ℝ) ≤ n := by
      have : (Mbig : ℝ) ≤ k * Mbig := le_mul_of_one_le_left (Nat.cast_nonneg _) (by linarith)
      linarith
    exact_mod_cast this
  have hpowle : k ^ ℓ ≤ n / Mbig := Nat.pow_log_le_self k (by omega)
  have hpowlt : n / Mbig < k ^ (ℓ + 1) := Nat.lt_pow_succ_log_self hk1 _
  have hℓ1 : 1 ≤ ℓ := by
    rw [hℓdef]
    refine Nat.le_log_of_pow_le hk1 ?_
    rw [pow_one, Nat.le_div_iff_mul_le hMpos]
    have : (k : ℝ) * Mbig ≤ n := by linarith
    exact_mod_cast this
  have hkℓ0 : (0 : ℝ) < (k : ℝ) ^ ℓ := by positivity
  have hlow : (Mbig : ℝ) ≤ (n : ℝ) / k ^ ℓ := by
    rw [le_div_iff₀ hkℓ0]
    have : k ^ ℓ * Mbig ≤ n := by
      have := Nat.mul_le_mul_right Mbig hpowle
      exact this.trans (Nat.div_mul_le_self n Mbig)
    have : ((k ^ ℓ * Mbig : ℕ) : ℝ) ≤ n := by exact_mod_cast this
    push_cast at this; linarith
  have hhigh : (n : ℝ) / k ^ ℓ ≤ k * Mbig + k := by
    rw [div_le_iff₀ hkℓ0]
    have h1 : n < (n / Mbig + 1) * Mbig := by
      have := Nat.lt_div_mul_add (a := n) hMpos
      rw [add_mul, one_mul]; exact this
    have h2 : n / Mbig + 1 ≤ k ^ (ℓ + 1) := hpowlt
    have h3 : (n : ℝ) < ((n / Mbig + 1 : ℕ) : ℝ) * Mbig := by exact_mod_cast h1
    have h4 : ((n / Mbig + 1 : ℕ) : ℝ) ≤ (k : ℝ) ^ (ℓ + 1) := by exact_mod_cast h2
    have h5 : ((n / Mbig + 1 : ℕ) : ℝ) * Mbig ≤ (k : ℝ) ^ (ℓ + 1) * Mbig :=
      mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg _)
    rw [pow_succ] at h5
    have hkk : (0 : ℝ) ≤ (k : ℝ) ^ ℓ * k := by positivity
    have hMb : (0 : ℝ) ≤ Mbig := Nat.cast_nonneg _
    nlinarith only [h3, h5, hkk, hMb]
  -- Corollary 7.5
  obtain ⟨Pt, R, h0, h⟩ := exists_cor75 part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε₁)
    (ρ := ρ) hk16 hα0 hαε hαρ hρ0 hρ32 hclsU hn0 hdivG hdeg34 (by linarith) (by linarith)
    (by linarith)
  have hG3' : ∀ x y, G.Adj x y → part x ≠ part y := hG3
  have hGloop : ∀ e ∈ crossE Pt k 1 G.edgeFinset \ R 1, ¬ e.IsDiag := by
    intro e he hd
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      have := (mem_filter.1 (mem_sdiff.1 he).1).1
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this
      exact this.ne rfl
  set G' := graphOf (crossE Pt k 1 G.edgeFinset \ R 1) with hG'
  have hG'E : G'.edgeFinset = crossE Pt k 1 G.edgeFinset \ R 1 := edgeFinset_graphOf hGloop
  -- the class sizes of the parts
  have hsizes : ∀ q < ℓ, ∀ i < k ^ q, ∀ j, M₀ ≤ #(cls part (Pt q i) j) := by
    intro q hq i hi j
    obtain ⟨N, hN, -⟩ := h.hsize q hq.le i hi
    have hb := (h.size_bounds h0 q hq.le i hi N hN).1
    have hkq : (n : ℝ) / k ^ ℓ ≤ n / k ^ q :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by linarith) hq.le)
    rw [hN j]
    have : (M₀ : ℝ) ≤ N := by linarith
    exact_mod_cast this
  have hfinal : ∀ t < k ^ ℓ, #(Pt ℓ t) ≤ B₀ := by
    intro t ht
    obtain ⟨N, hN, -⟩ := h.hsize ℓ le_rfl t ht
    have hb := (h.size_bounds h0 ℓ le_rfl t ht N hN).2
    rw [card_eq_three_mul hN, hB₀]
    have : (N : ℝ) ≤ k * Mbig + k + 2 := by linarith
    have : N ≤ k * Mbig + k + 2 := by exact_mod_cast this
    omega
  -- the absorbers
  have hne : (univ.filter fun v => part v = 0).Nonempty := by
    rw [← card_pos, hcls 0]; exact hn0
  obtain ⟨w₀, -⟩ := hne
  set s : ℕ := ⌊(1 / 4 - ε₁ / 2) * (n : ℝ)⌋₊ with hs
  have hnk : (n : ℝ) / k ≤ ε₁ * n / 256 := by
    rw [div_le_iff₀ (by linarith)]
    have := (div_le_iff₀ hε₁0).1 hk
    have := mul_le_mul_of_nonneg_right this hn0R.le
    linarith
  have hρα : (ρ + α) * n ≤ ε₁ * n / 64 := by
    have h1 : ρ ≤ ε₁ / 2 ^ 40 := by
      rw [hρdef, div_le_div_iff₀ (by positivity) (by norm_num)]
      have : (1 : ℝ) ≤ (k : ℝ) ^ 2 := one_le_pow₀ (by linarith)
      have h40 : (2 : ℝ) ^ 40 ≤ 2 ^ 40 * (k : ℝ) ^ 2 := by linarith
      exact mul_le_mul_of_nonneg_left h40 hε₁0.le
    have h2 : ρ + α ≤ ε₁ / 64 := by linarith
    have := mul_le_mul_of_nonneg_right h2 hn0R.le
    linarith
  have h2n : (2 : ℝ) ≤ ε₁ * n / 64 := by
    have h1 : 2 ^ 12 / ε₁ ≤ (n : ℝ) := by linarith
    have := (div_le_iff₀ hε₁0).1 h1
    linarith
  have hnon : ∀ x (i : Fin 3), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G'.Adj x w) ≤ s := by
    intro x i hi
    refine Nat.le_floor ?_
    have h1 := h.nonnbr_cross h0 hℓ1 x i hi
    have h2 := hdegG x i hi
    have p : (3 / 4 + ε₁) * (n : ℝ) ≤ (δ + ε) * n :=
      mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
    linarith
  have hTle : k ^ ℓ ≤ n / Mbig := hpowle
  have hθR : 16 * (P2 : ℝ) * aB ^ 2 / (ε₁ * Mbig) ≤ θ := by
    rw [hθ]; push_cast; linarith [Nat.le_ceil (16 * (P2 : ℝ) * aB ^ 2 / (ε₁ * Mbig))]
  have hθ0 : 0 < θ := by rw [hθ]; omega
  have hroom : 4 * (θ + aB + P2 * aB) + 2 * (k ^ ℓ * P2) * aB ^ 2 / θ + aB <
      n - 4 * s - 4 - B₀ := by
    have hdiv : ((2 * (k ^ ℓ * P2) * aB ^ 2 / θ : ℕ) : ℝ) ≤ ε₁ * n / 8 := by
      refine le_trans Nat.cast_div_le ?_
      have hθpos : (0 : ℝ) < θ := by exact_mod_cast hθ0
      rw [div_le_iff₀ hθpos]
      have hT : ((k ^ ℓ : ℕ) : ℝ) * Mbig ≤ n := by
        have : k ^ ℓ * Mbig ≤ n :=
          (Nat.mul_le_mul_right Mbig hTle).trans (Nat.div_mul_le_self n Mbig)
        exact_mod_cast this
      have hMR : (0 : ℝ) < Mbig := by exact_mod_cast hMpos
      have hθ' : 16 * (P2 : ℝ) * aB ^ 2 ≤ θ * (ε₁ * Mbig) := by
        rwa [div_le_iff₀ (by positivity)] at hθR
      push_cast
      have hP : (0 : ℝ) ≤ (P2 : ℝ) * aB ^ 2 := by positivity
      have hk' : (0 : ℝ) ≤ ((k : ℝ) ^ ℓ) := by positivity
      push_cast at hT
      have q1 : 2 * ((k : ℝ) ^ ℓ * P2) * aB ^ 2 ≤ (k : ℝ) ^ ℓ * (θ * (ε₁ * Mbig)) / 8 := by
        have := mul_le_mul_of_nonneg_left hθ' hk'
        nlinarith only [this]
      have q2 : (k : ℝ) ^ ℓ * (θ * (ε₁ * Mbig)) ≤ θ * ε₁ * n := by
        have hθε : (0 : ℝ) ≤ θ * ε₁ := by positivity
        have := mul_le_mul_of_nonneg_left hT hθε
        nlinarith only [this]
      linarith
    have hsR : (s : ℝ) ≤ (1 / 4 - ε₁ / 2) * n := Nat.floor_le (by nlinarith)
    have hreal : ((4 * (θ + aB + P2 * aB) + 2 * (k ^ ℓ * P2) * aB ^ 2 / θ + aB + 4 * s + 4 + B₀ :
        ℕ) : ℝ) < n := by
      push_cast
      have hC : 4 * ((θ : ℝ) + aB + P2 * aB) + aB + B₀ + 8 < ε₁ * n := by
        have h1 : (4 * (Cabs : ℝ) + aB + B₀ + 8) / ε₁ < n := by linarith
        rw [div_lt_iff₀ hε₁0] at h1
        rw [hCabs] at h1; push_cast at h1
        linarith
      push_cast at hdiv
      linarith
    have := Nat.cast_lt.1 hreal
    omega
  rw [haB, hP2] at hroom
  obtain ⟨A, hAG', hAdec, hAdeg, hAbs⟩ := exists_final_absorbers G' part w₀ hcls hnon (Pt ℓ)
    (fun t ht t' ht' htt => (h.hlev ℓ le_rfl).1 t ht t' ht' htt) hfinal G.edgeFinset
    (fun x y hxy => hG3' x y (by rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy))
    hθ0 hroom
  rw [hG'E] at hAG'
  have hAX : ∀ e ∈ A, e ∈ crossE Pt k 1 G.edgeFinset ∧ e ∉ R 1 := fun e he =>
    ⟨(mem_sdiff.1 (hAG' he)).1, (mem_sdiff.1 (hAG' he)).2⟩
  have hAG : A ⊆ G.edgeFinset := fun e he => (mem_filter.1 (hAX e he).1).1
  have hAdegR : ∀ v, (edeg A v : ℝ) ≤ ε₁ / 64 * n / k := by
    intro v
    have h1 : (edeg A v : ℝ) ≤ Cabs := by
      rw [hCabs, haB, hP2]; exact_mod_cast hAdeg v
    have h2 : 64 * (k : ℝ) * Cabs / ε₁ < n := by linarith
    rw [div_lt_iff₀ hε₁0] at h2
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < k)]
    have p := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 64 * k)
    linarith
  -- Lemma 11.2
  have hdegG₁ : ∀ v (j : Fin 3), j ≠ part v →
      (δ + ε₁) * n ≤ #((cls part univ j).filter (G.Adj v)) := fun v j hj =>
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)) (hdegG v j hj)
  obtain ⟨L, hLA, hLin, hdec⟩ := h112 W G part n ℓ α (α / (12 * k)) Pt R A hαα₀ h h0 hG3' hdegG₁
    hsizes hAG hAX hAdec hAdegR
  -- the leftover is balanced and absorbed
  have hA3 : ∀ x y, s(x, y) ∈ A → part x ≠ part y := fun x y hxy =>
    hG3' x y (by have := hAG hxy; rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this)
  have hLbal : ∀ v j j', j ≠ part v → j' ≠ part v →
      dg L v (cls part univ j) = dg L v (cls part univ j') := by
    intro v j j' hj hj'
    have hGb : dg G.edgeFinset v (cls part univ j) = dg G.edgeFinset v (cls part univ j') := by
      rw [dg_edgeFinset, dg_edgeFinset]; exact hdivG v j j' hj hj'
    have h1 := dg_balance_sdiff part hAG v hGb (dg_cls_univ_of_hasTriDecomp part hAdec hA3 v hj hj')
    have hD3 : ∀ x y, s(x, y) ∈ (G.edgeFinset \ A) \ L → part x ≠ part y := fun x y hxy =>
      hG3' x y (by
        have := (mem_sdiff.1 (mem_sdiff.1 hxy).1).1
        rwa [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this)
    have h2 := dg_cls_univ_of_hasTriDecomp part hdec hD3 v hj hj'
    have h3 := dg_sdiff_add (sdiff_subset : (G.edgeFinset \ A) \ L ⊆ G.edgeFinset \ A) v
      (cls part univ j)
    have h4 := dg_sdiff_add (sdiff_subset : (G.edgeFinset \ A) \ L ⊆ G.edgeFinset \ A) v
      (cls part univ j')
    rw [Finset.sdiff_sdiff_eq_self hLA] at h3 h4
    omega
  have hAL : Disjoint A L := disjoint_left.2 fun e h1 h2 => (mem_sdiff.1 (hLA h2)).2 h1
  have hAbsL := hAbs L (hLA.trans sdiff_subset) hLin hLbal hAL
  have hall : G.edgeFinset = ((G.edgeFinset \ A) \ L) ∪ (A ∪ L) := by
    ext e
    simp only [mem_union, mem_sdiff]
    constructor
    · intro he; tauto
    · rintro (⟨⟨he, -⟩, -⟩ | he | he)
      · exact he
      · exact hAG he
      · exact (mem_sdiff.1 (hLA he)).1
  have hfin : HasTriDecomp G.edgeFinset := by
    rw [hall]
    refine hdec.union hAbsL (disjoint_left.2 fun e h1 h2 => ?_)
    obtain ⟨h1a, hL⟩ := mem_sdiff.1 h1
    obtain ⟨-, hA⟩ := mem_sdiff.1 h1a
    rcases mem_union.1 h2 with h2 | h2
    · exact hA h2
    · exact hL h2
  exact isTriangleDecomp_of_hasTriDecomp G hfin

/-- **Corollary 1.6 for triangles, unconditionally**, with the fractional threshold bound
`δ̂*_{K₃} ≤ 0.769 - 1/20000` of Allsop, Bowtell, Lesgourgues and Petrova. -/
theorem cor16_ablp : Cor16 (769 / 1000 - 1 / 20000) :=
  cor16_of_fracThresholdLE fracThresholdLE_ablp (by norm_num)

end BKLOT
