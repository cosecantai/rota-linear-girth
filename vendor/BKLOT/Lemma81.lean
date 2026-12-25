/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Bridge81
public import BKLOT.Core81b

/-!
# Lemma 8.1: approximate decompositions with a leftover of small maximum degree

Let `δ̂*_{K₃} ≤ δ` with `3/4 ≤ δ`. For `1/n ≪ α ≪ γ, ε`, every tripartite edge set `G` with parts
of size `n`, minimum partite degree at least `(δ + ε) n` and `|d(v, V_j) - d(v, V_j')| ≤ α n`
contains `H` with `Δ(H) ≤ γ n` such that `G - H` has a triangle decomposition.

The proof replaces the regularity argument of the paper: a sparse random reserve `R` is set
aside (`exists_reserve81`), a subgraph of small maximum degree is removed to make the rest
divisible (`exists_divisible_removal`), the rest is approximately decomposed (`exists_approx_packing`),
and the vertices of large leftover degree are covered by stars completed with matchings in the
reserve (`core81`).
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The degree into a class splits along a subset. -/
theorem dcl_sdiff_add (part : W → Fin 3) {G R : Finset (Sym2 W)} (h : R ⊆ G) (v : W) (j : Fin 3) :
    dcl part (G \ R) v j + dcl part R v j = dcl part G v j := by
  unfold dcl
  have h1 : (cl part j).filter (fun w => s(v, w) ∈ G \ R) =
      ((cl part j).filter fun w => s(v, w) ∈ G).filter (fun w => ¬ s(v, w) ∈ R) := by
    ext w
    simp only [mem_filter, mem_sdiff, and_assoc]
  have h2 : (cl part j).filter (fun w => s(v, w) ∈ R) =
      ((cl part j).filter fun w => s(v, w) ∈ G).filter (fun w => s(v, w) ∈ R) := by
    ext w
    simp only [mem_filter]
    constructor
    · rintro ⟨hw, hr⟩; exact ⟨⟨hw, h hr⟩, hr⟩
    · rintro ⟨⟨hw, -⟩, hr⟩; exact ⟨hw, hr⟩
  rw [h1, h2, add_comm, card_filter_add_card_filter_not]

theorem dcl_le (part : W → Fin 3) (G : Finset (Sym2 W)) {n : ℕ} (hn : ∀ j, #(cl part j) = n)
    (v : W) (j : Fin 3) : dcl part G v j ≤ n :=
  (hn j) ▸ card_le_card (filter_subset _ _)

theorem dcl_mono (part : W → Fin 3) {G G' : Finset (Sym2 W)} (h : G ⊆ G') (v : W) (j : Fin 3) :
    dcl part G v j ≤ dcl part G' v j :=
  card_le_card fun w hw => mem_filter.2 ⟨(mem_filter.1 hw).1, h (mem_filter.1 hw).2⟩

theorem card_nonnbr (part : W → Fin 3) (G : Finset (Sym2 W)) {n : ℕ}
    (hn : ∀ j, #(cl part j) = n) (v : W) (j : Fin 3) :
    #((cl part j).filter fun y => s(v, y) ∉ G) + dcl part G v j = n := by
  rw [← hn j, add_comm]
  exact card_filter_add_card_filter_not _

theorem card_nbh_le (part : W → Fin 3) (G : Finset (Sym2 W)) (B : Finset W) (b : W) (k : Fin 3) :
    #(nbh part G B b k) ≤ dcl part G b (part b + k) :=
  card_le_card fun x hx => mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.1⟩

theorem dcl_le_card_nbh (part : W → Fin 3) (G : Finset (Sym2 W)) (B : Finset W) (b : W)
    (k : Fin 3) : dcl part G b (part b + k) ≤ #(nbh part G B b k) + #B := by
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro x hx
  obtain ⟨hxc, hxG⟩ := mem_filter.1 hx
  by_cases hxB : x ∈ B
  · exact mem_union_right _ hxB
  · exact mem_union_left _ (mem_filter.2 ⟨hxc, hxG, hxB⟩)

theorem card_univ_of_cl {part : W → Fin 3} {n : ℕ} (hn : ∀ j, #(cl part j) = n) :
    Fintype.card W = 3 * n := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := part) (t := univ) fun _ _ => mem_univ _]
  simp only [Fin.sum_univ_three]
  have h0 := hn 0; have h1 := hn 1; have h2 := hn 2
  unfold cl at h0 h1 h2
  omega

/-- The failure probability of the reserve is small for large `n`. -/
theorem reserve_big {β ρ κ : ℝ} (hβ : 0 < β) (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 18 * (3 * (n : ℝ)) * Real.exp (-(β ^ 2 * n / 4)) +
      9 * 4 ^ n * Real.exp (-(ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16)) < 1 := by
  refine ⟨⌈3456 / β ^ 4 + 48 / (ρ ^ 2 * κ) + 18⌉₊ + 1, fun n hn => ?_⟩
  have hn' : 3456 / β ^ 4 + 48 / (ρ ^ 2 * κ) + 18 < (n : ℝ) := by
    have := Nat.le_ceil (3456 / β ^ 4 + 48 / (ρ ^ 2 * κ) + 18)
    have h2 : ((⌈3456 / β ^ 4 + 48 / (ρ ^ 2 * κ) + 18⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hd1 : 0 ≤ 3456 / β ^ 4 := by positivity
  have hd2 : 0 ≤ 48 / (ρ ^ 2 * κ) := by positivity
  have hn0 : (0 : ℝ) < n := by linarith
  -- the degree events
  have ha : 18 * (3 * (n : ℝ)) * Real.exp (-(β ^ 2 * n / 4)) < 1 / 2 := by
    set u : ℝ := β ^ 2 * n / 4 with hu
    have hu0 : 0 ≤ u := by positivity
    have hexp : u ^ 2 / 2 ≤ Real.exp u := by
      have := Real.pow_div_factorial_le_exp u hu0 2
      simpa [Nat.factorial] using this
    have h1 : 3456 < β ^ 4 * n := by
      have : 3456 / β ^ 4 < n := by linarith
      rwa [div_lt_iff₀ (by positivity), mul_comm] at this
    have h2 : 54 * (n : ℝ) < u ^ 2 / 4 := by
      have hsq : u ^ 2 / 4 = β ^ 4 * n * n / 64 := by rw [hu]; ring
      rw [hsq]
      have := mul_lt_mul_of_pos_right h1 hn0
      linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos u)]
    linarith
  -- the pair events
  have hb : 9 * (4 : ℝ) ^ n * Real.exp (-(ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16)) < 1 / 2 := by
    have h4 : (4 : ℝ) ^ n ≤ Real.exp (2 * n) := by
      have h42 : (4 : ℝ) ≤ Real.exp 2 := by
        have h1 := Real.add_one_le_exp 1
        have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith
      calc (4 : ℝ) ^ n ≤ Real.exp 2 ^ n := pow_le_pow_left₀ (by norm_num) h42 n
        _ = Real.exp (2 * n) := by rw [← Real.exp_nat_mul]; congr 1; ring
    have hv : 3 * (n : ℝ) ≤ ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16 := by
      have : 48 / (ρ ^ 2 * κ) ≤ n := by linarith
      rw [div_le_iff₀ (by positivity)] at this
      nlinarith
    have hexp : (4 : ℝ) ^ n * Real.exp (-(ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16)) ≤ Real.exp (-(n : ℝ)) := by
      calc (4 : ℝ) ^ n * Real.exp (-(ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16))
          ≤ Real.exp (2 * n) * Real.exp (-(ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16)) :=
            mul_le_mul_of_nonneg_right h4 (Real.exp_pos _).le
        _ = Real.exp (2 * n - ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16) := by
            rw [← Real.exp_add]; congr 1
        _ ≤ Real.exp (-(n : ℝ)) := Real.exp_le_exp.2 (by linarith)
    have hn1 : (n : ℝ) + 1 ≤ Real.exp n := by linarith [Real.add_one_le_exp (n : ℝ)]
    have hen : Real.exp (-(n : ℝ)) ≤ 1 / (n + 1) := by
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by positivity) hn1
    have h18 : 9 * (1 / ((n : ℝ) + 1)) < 1 / 2 := by
      rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith
    calc 9 * (4 : ℝ) ^ n * Real.exp (-(ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16))
        = 9 * ((4 : ℝ) ^ n * Real.exp (-(ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16))) := by ring
      _ ≤ 9 * (1 / ((n : ℝ) + 1)) := by gcongr; exact hexp.trans hen
      _ < 1 / 2 := h18
  linarith

/-- The arithmetic condition of `exists_divisible_removal`. -/
theorem hroom81 {n D a c : ℕ} (hn : 32 < n) (hc : 2 * a + 1 ≤ c) (hc0 : 0 < c)
    (h32 : 32 * (c + a + (a + 1)) ≤ n) (hD : 3 * n ≤ 4 * D) :
    (n - D) * (c + a + (a + 1)) + 2 * (c + a + (a + 1)) ^ 2 + 2 * (c + a + (a + 1)) < D * c := by
  set h := c + a + (a + 1) with hh
  set m := n - D with hm
  have hm4 : 4 * m ≤ n := by omega
  have hh2 : h ≤ 2 * c := by omega
  have e1 : 4 * m * h ≤ n * h := Nat.mul_le_mul_right h hm4
  have e2 : n * h ≤ n * (2 * c) := Nat.mul_le_mul_left n hh2
  have e3 : 32 * h * h ≤ n * h := Nat.mul_le_mul_right h h32
  have e4 : 3 * n * c ≤ 4 * D * c := Nat.mul_le_mul_right c hD
  have e5 : 32 * c < n * c := Nat.mul_lt_mul_of_pos_right hn hc0
  nlinarith [e1, e2, e3, e4, e5]

-- the parameter bookkeeping is a long elaboration
set_option maxHeartbeats 3200000 in
/-- **Lemma 8.1** (for triangles, from the fractional threshold). -/
theorem lemma81 {δ : ℝ} (hfrac : FracThresholdLE δ) (hδ : 3 / 4 ≤ δ) {ε γ : ℝ} (hε : 0 < ε)
    (hγ : 0 < γ) :
    ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (part : W → Fin 3)
      (G : Finset (Sym2 W)) (n : ℕ), n₀ ≤ n → (∀ j, #(cl part j) = n) →
      (∀ x y, s(x, y) ∈ G → part x ≠ part y) →
      (∀ v j j', j ≠ part v → j' ≠ part v → (dcl part G v j : ℝ) ≤ dcl part G v j' + α * n) →
      (∀ v j, j ≠ part v → (δ + ε) * n ≤ dcl part G v j) →
      ∃ H ⊆ G, HasTriDecomp (G \ H) ∧ ∀ v, (edeg H v : ℝ) ≤ γ * n := by
  -- the constants
  set c₀ : ℝ := min (min ε γ) (1 / 4) with hc₀
  have hc₀0 : 0 < c₀ := lt_min (lt_min hε hγ) (by norm_num)
  have hc₀ε : c₀ ≤ ε := (min_le_left _ _).trans (min_le_left _ _)
  have hc₀γ : c₀ ≤ γ := (min_le_left _ _).trans (min_le_right _ _)
  have hc₀4 : c₀ ≤ 1 / 4 := min_le_right _ _
  set ρ : ℝ := c₀ / 16 with hρ
  set β : ℝ := c₀ / 1024 with hβ
  set κ : ℝ := c₀ ^ 2 / 256 with hκ
  set η : ℝ := c₀ ^ 4 / 2 ^ 18 with hη
  have hρ0 : 0 < ρ := by positivity
  have hβ0 : 0 < β := by positivity
  have hκ0 : 0 < κ := by positivity
  have hη0 : 0 < η := by positivity
  obtain ⟨N₁, hN₁⟩ := reserve_big hβ0 hρ0 hκ0
  obtain ⟨N₂, hN₂⟩ := exists_approx_packing hfrac (ε / 2) η (by positivity) hη0
  refine ⟨β, hβ0, max (max N₁ N₂) (⌈1024 / c₀⌉₊ + 33), fun W _ _ part G n hn hcl hG3 hbal hmin => ?_⟩
  classical
  have hnN₁ : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hnN₂ : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnbig : ((⌈1024 / c₀⌉₊ + 33 : ℕ) : ℝ) ≤ n := by exact_mod_cast le_trans (le_max_right _ _) hn
  push_cast at hnbig
  have hcn : 1024 ≤ c₀ * n := by
    have := Nat.le_ceil (1024 / c₀)
    have h2 : 1024 / c₀ ≤ n := by linarith
    rwa [div_le_iff₀ hc₀0, mul_comm] at h2
  have hn33 : (33 : ℝ) ≤ n := by linarith [Nat.cast_nonneg (α := ℝ) ⌈1024 / c₀⌉₊]
  have hn33' : 33 ≤ n := by exact_mod_cast hn33
  have hnR : (0 : ℝ) < n := by linarith
  have hn0 : 0 < n := by omega
  have hdclle : ∀ (X : Finset (Sym2 W)) v j, (dcl part X v j : ℝ) ≤ n := fun X v j => by
    exact_mod_cast dcl_le part X hcl v j
  have hne12 : ∀ t : Fin 3, t + 1 ≠ t + 2 := by decide
  have hne1 : ∀ t : Fin 3, t + 1 ≠ t := by decide
  have hne2 : ∀ t : Fin 3, t + 2 ≠ t := by decide
  -- Step 1: the reserve
  obtain ⟨R, hRG, hR1, hR2⟩ := exists_reserve81 part G (n := n) (ρ := ρ) (β := β) (κ := κ)
    hρ0.le (by linarith) hβ0 hκ0 hρ0 hcl hn0
    (by rw [card_univ_of_cl hcl]; push_cast; exact hN₁ n hnN₁)
  have hRle : ∀ v j, (dcl part R v j : ℝ) ≤ (ρ + β) * n := fun v j => by
    have h1 := (abs_le.1 (hR1 v j)).2
    have h2 := hdclle G v j
    nlinarith
  -- Step 2: making the rest divisible
  set G₁ := G \ R with hG₁
  have hG₁split : ∀ v j, (dcl part G₁ v j : ℝ) = dcl part G v j - dcl part R v j := fun v j => by
    rw [← dcl_sdiff_add part hRG v j]; push_cast; ring
  set D : ℕ := ⌈(3 / 4 + c₀ / 2) * n⌉₊ with hD
  set a : ℕ := ⌊3 * β * n⌋₊ with ha
  set c : ℕ := ⌊c₀ / 16 * n⌋₊ with hc
  have hDle : ∀ v j, j ≠ part v → D ≤ dcl part G₁ v j := fun v j hj => by
    refine Nat.ceil_le.2 ?_
    rw [hG₁split]
    have := hmin v j hj
    have := hRle v j
    nlinarith
  have hD34 : 3 * n ≤ 4 * D := by
    have h1 : (3 / 4 + c₀ / 2) * n ≤ (D : ℝ) := Nat.le_ceil _
    have h2 : (3 * n : ℝ) ≤ 4 * D := by nlinarith
    exact_mod_cast h2
  have hbal₁ : ∀ v j j', j ≠ part v → j' ≠ part v → dcl part G₁ v j ≤ dcl part G₁ v j' + a := by
    intro v j j' hj hj'
    have hreal : (dcl part G₁ v j : ℝ) - dcl part G₁ v j' ≤ 3 * β * n := by
      rw [hG₁split, hG₁split]
      have h1 := hbal v j j' hj hj'
      have h2 := abs_le.1 (hR1 v j)
      have h3 := abs_le.1 (hR1 v j')
      have h4 := hdclle G v j
      have h5 := hdclle G v j'
      by_cases hle : (dcl part G v j : ℝ) ≤ dcl part G v j'
      · nlinarith
      · nlinarith
    by_cases hle : dcl part G₁ v j ≤ dcl part G₁ v j'
    · omega
    · have hk : ((dcl part G₁ v j - dcl part G₁ v j' : ℕ) : ℝ) ≤ 3 * β * n := by
        rw [Nat.cast_sub (by omega)]; exact hreal
      have := Nat.le_floor hk
      omega
  have hc_lo : c₀ / 16 * n - 1 < (c : ℝ) := by
    have := Nat.lt_floor_add_one (c₀ / 16 * n); linarith
  have hc_hi : (c : ℝ) ≤ c₀ / 16 * n := Nat.floor_le (by positivity)
  have ha_hi : (a : ℝ) ≤ 3 * β * n := Nat.floor_le (by positivity)
  have hca : 2 * a + 1 ≤ c := by
    have : (2 * a + 1 : ℝ) < c + 1 := by rw [hβ] at ha_hi; nlinarith
    have : (2 * a + 1 : ℝ) ≤ c := by
      have h' : ((2 * a + 1 : ℕ) : ℝ) < ((c + 1 : ℕ) : ℝ) := by push_cast; linarith
      have := Nat.cast_lt.1 h'
      exact_mod_cast Nat.lt_succ_iff.1 this
    exact_mod_cast this
  have hc0 : 0 < c := by omega
  have h32 : 32 * (c + a + (a + 1)) ≤ n := by
    have : (32 * (c + a + (a + 1)) : ℝ) ≤ n := by
      have : (c + a + (a + 1) : ℝ) ≤ 2 * c := by exact_mod_cast (by omega : c + a + (a + 1) ≤ 2 * c)
      nlinarith
    exact_mod_cast this
  obtain ⟨H₁, hH₁, hdiv₁, hH₁le⟩ := exists_divisible_removal part G₁ hcl hn0
    (fun x y h => hG3 x y (mem_sdiff.1 h).1) hDle hbal₁ (hroom81 (by omega) hca hc0 h32 hD34)
  have hhi : ((c + a + (a + 1) : ℕ) : ℝ) ≤ c₀ / 8 * n := by
    have : c + a + (a + 1) ≤ 2 * c := by omega
    have : ((c + a + (a + 1) : ℕ) : ℝ) ≤ 2 * c := by exact_mod_cast this
    linarith
  -- Step 3: the approximate decomposition
  set G' := G₁ \ H₁ with hG'
  have hG'split : ∀ v j, (dcl part G' v j : ℝ) = dcl part G₁ v j - dcl part H₁ v j := fun v j => by
    rw [← dcl_sdiff_add part hH₁ v j]; push_cast; ring
  have hG'G : G' ⊆ G := sdiff_subset.trans sdiff_subset
  have hG'R : Disjoint G' R := disjoint_left.2 fun e he heR => (mem_sdiff.1 (mem_sdiff.1 he).1).2 heR
  obtain ⟨P, hP, hPG', hPcount⟩ := hN₂ W part G' n hnN₂ hcl
    (fun x y h => hG3 x y (hG'G h)) hdiv₁ (fun v j hj => by
      rw [hG'split, hG₁split]
      have h1 := hmin v j hj
      have h2 := hRle v j
      have h3 : (dcl part H₁ v j : ℝ) ≤ c₀ / 8 * n := le_trans (by exact_mod_cast hH₁le v j) hhi
      nlinarith)
  -- Step 4: the vertices of large leftover degree
  set L := G' \ P.biUnion triEdges with hL
  set θ : ℕ := ⌊c₀ / 8 * n⌋₊ with hθ
  set B := univ.filter fun v => θ < edeg L v with hBdef
  have hLloop : ∀ e ∈ L, ¬ e.IsDiag := by
    intro e he hd
    induction e using Sym2.ind with
    | _ u w =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      exact hG3 u u (hG'G (mem_sdiff.1 he).1) rfl
  have hBcard : (#B : ℝ) ≤ c₀ ^ 3 / 2 ^ 14 * n := by
    have hsum : (θ + 1) * #B ≤ 2 * #L := by
      rw [← sum_edeg L hLloop]
      calc (θ + 1) * #B = ∑ _v ∈ B, (θ + 1) := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ B, edeg L v := sum_le_sum fun v hv => (mem_filter.1 hv).2
        _ ≤ ∑ v, edeg L v := sum_le_sum_of_subset (subset_univ _)
    have hθ1 : c₀ / 8 * n < (θ + 1 : ℝ) := Nat.lt_floor_add_one _
    have hsumR : ((θ : ℝ) + 1) * #B ≤ 2 * (η * (n : ℝ) ^ 2) := by
      have : (((θ + 1) * #B : ℕ) : ℝ) ≤ ((2 * #L : ℕ) : ℝ) := by exact_mod_cast hsum
      push_cast at this
      linarith
    have hB0 : (0 : ℝ) ≤ #B := Nat.cast_nonneg _
    have : c₀ / 8 * n * #B ≤ 2 * (η * (n : ℝ) ^ 2) := by nlinarith
    rw [hη] at this
    have h' : c₀ * (n * #B) ≤ c₀ * (c₀ ^ 3 / 2 ^ 14 * n * n) := by nlinarith
    have h'' := le_of_mul_le_mul_left h' hc₀0
    nlinarith
  -- the parameters of the star cover
  set d : ℕ := ⌈c₀ / 8 * n⌉₊ with hd
  set D₀ : ℕ := ⌈(3 / 4 + c₀) * n⌉₊ with hD₀
  have hd_lo : c₀ / 8 * n ≤ (d : ℝ) := Nat.le_ceil _
  have hd_hi : (d : ℝ) < c₀ / 8 * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hD₀le : ∀ v j, j ≠ part v → D₀ ≤ dcl part G v j := fun v j hj => by
    refine Nat.ceil_le.2 ?_
    have := hmin v j hj
    nlinarith
  have hD₀lo : (3 / 4 + c₀) * n ≤ (D₀ : ℝ) := Nat.le_ceil _
  have hBsmall : (#B : ℝ) ≤ c₀ * n / 64 := by
    have hc3 : c₀ ^ 3 ≤ c₀ := by
      have : c₀ ^ 2 ≤ 1 := by nlinarith
      nlinarith
    have : c₀ ^ 3 / 2 ^ 14 * n ≤ c₀ * n / 64 := by
      have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      nlinarith
    linarith
  have hγn : c₀ * n ≤ γ * n := mul_le_mul_of_nonneg_right hc₀γ (Nat.cast_nonneg _)
  have hβn : β * n = c₀ * n / 1024 := by rw [hβ]; ring
  obtain ⟨H, hHG, hHdec, hHout, hHin⟩ := core81 part G R G' P B (σ := n - D₀) (d := d) (θ := θ)
    hcl hRG hG'G hG'R hP hPG' (fun v => by simp only [hBdef, mem_filter, mem_univ, true_and]; exact Iff.rfl)
    (fun x j hj => by
      have h1 := card_nonnbr part G hcl x j
      have h2 := hD₀le x j hj
      omega)
    (fun b hb => by
      have h1 := dcl_le_card_nbh part G B b 2
      have h2 := hD₀le b (part b + 2) (hne2 _)
      have h3 : 2 * n + #B ≤ 3 * D₀ := by
        have : (2 * n + #B : ℝ) ≤ 3 * D₀ := by
          have : (0 : ℝ) ≤ c₀ * n := by positivity
          nlinarith
        exact_mod_cast this
      omega)
    (fun b hb => by
      have h1 := card_nbh_le part G B b 1
      have h2 := dcl_le_card_nbh part G B b 2
      have h3 := hbal b (part b + 1) (part b + 2) (hne1 _) (hne2 _)
      have h5 : 2 * dcl part G b (part b + 1) + 2 * #B ≤ 2 * dcl part G b (part b + 2) + d := by
        have : (2 * dcl part G b (part b + 1) + 2 * #B : ℝ) ≤ 2 * dcl part G b (part b + 2) + d := by
          linarith
        exact_mod_cast this
      omega)
    (fun i j S T hS hT hST => by
      have hG : κ * (n : ℝ) ^ 2 ≤ #(eST G S T) := by
        have : ((d * d : ℕ) : ℝ) ≤ ((4 * #(eST G S T) : ℕ) : ℝ) := by exact_mod_cast hST
        push_cast at this
        rw [hκ]
        nlinarith
      have hRST := hR2 i j S T hS hT hG
      have : (#B * n : ℝ) < #(eST R S T) := by
        rw [hρ, hκ] at *
        nlinarith
      exact_mod_cast this)
  refine ⟨H, hHG, hHdec, fun v => ?_⟩
  by_cases hvB : v ∈ B
  · -- a vertex of large leftover degree
    have h1 := hHin v hvB
    have h2 := dcl_le_card_nbh part G B v 1
    have h3 := edeg_eq_dcl part hG3 v
    have h4 := hbal v (part v + 2) (part v + 1) (hne2 _) (hne1 _)
    have h5 : (edeg H v : ℝ) + 2 * (dcl part G v (part v + 1) - #B) ≤
        dcl part G v (part v + 1) + dcl part G v (part v + 2) + 2 * d := by
      have : ((edeg H v + 2 * #(nbh part G B v 1) : ℕ) : ℝ) ≤ ((edeg G v + 2 * d : ℕ) : ℝ) := by
        exact_mod_cast h1
      rw [h3] at this
      push_cast at this
      have h2' : (dcl part G v (part v + 1) : ℝ) ≤ #(nbh part G B v 1) + #B := by exact_mod_cast h2
      linarith
    have hcn' := hcn
    linarith
  · -- the other vertices
    have h1 := hHout v hvB
    have hsd : (G \ R) \ G' = H₁ := by
      rw [← hG₁, hG', Finset.sdiff_sdiff_eq_self hH₁]
    rw [hsd] at h1
    have hR3 : ∀ x y, s(x, y) ∈ R → part x ≠ part y := fun x y h => hG3 x y (hRG h)
    have hH3 : ∀ x y, s(x, y) ∈ H₁ → part x ≠ part y := fun x y h =>
      hG3 x y (mem_sdiff.1 (hH₁ h)).1
    have e1 := edeg_eq_dcl part hR3 v
    have e2 := edeg_eq_dcl part hH3 v
    have r1 := hRle v (part v + 1)
    have r2 := hRle v (part v + 2)
    have q1 : (dcl part H₁ v (part v + 1) : ℝ) ≤ c₀ / 8 * n :=
      le_trans (by exact_mod_cast hH₁le v _) hhi
    have q2 : (dcl part H₁ v (part v + 2) : ℝ) ≤ c₀ / 8 * n :=
      le_trans (by exact_mod_cast hH₁le v _) hhi
    have hθle : (θ : ℝ) ≤ c₀ / 8 * n := Nat.floor_le (by positivity)
    have : (edeg H v : ℝ) ≤ edeg R v + edeg H₁ v + θ + 2 * #B := by exact_mod_cast h1
    rw [e1, e2] at this
    push_cast at this
    rw [hρ, hβ] at r1 r2
    linarith

end BKLOT
