/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma111Set
public import BKLOT.Lemma111Pot
public import BKLOT.Balance101
public import BKLOT.Cor75

/-!
# Lemma 11.1 of BKLOT for triangles

Let `δ̂*_{K₃} ≤ δ` with `3/4 ≤ δ`, `64/ε ≤ k` and `ρ ≤ ε/(2^32 k)`. There is `α > 0` such that for
large `n` the following holds. Let `E` be a `K₃`-divisible tripartite edge set with classes of
size `n`, partitioned into `k` parts `P i` whose cells have `⌊n/k⌋` or `⌊n/k⌋ + 1` vertices; let
`G₀` consist of edges inside the parts, `G₁ = E - G₀`, and let `R` consist of crossing edges.
Suppose that (a) degrees into the cells of its own part are balanced up to `α n/k`; (b) `G₁` has
relative degree at least `δ + ε` into every cell of another class; (c)–(e) `R` has the degree,
codegree and balance properties of a random subgraph of density `ρ`, and (f) for `x ∉ U`, `y ∈ U`,
`y` sees at least `ρ d_{x,U_j}/2 + ρ |U_j|/64` vertices of `N_R(x, U_j)` in `G₁`. Then there is a
set `H` of edges of `G₁` inside the parts, of maximum degree at most `9 ρ n`, such that the
crossing edges of `E` together with `H` have a triangle decomposition.
-/

@[expose] public section

open Finset

namespace BKLOT

section Helpers

variable {V : Type*} [Fintype V] [DecidableEq V] {P : ℕ → Finset V} {k : ℕ}

theorem dg_crossK_own {E X : Finset (Sym2 V)} (hX : X ⊆ crossK P k E) {i : ℕ} (hi : i < k)
    {v : V} (hv : v ∈ P i) {T : Finset V} (hT : T ⊆ P i) : dg X v T = 0 := by
  unfold dg nbIn
  rw [card_eq_zero, filter_eq_empty_iff]
  intro z hz h
  exact not_mem_crossK_of (E := E) hi hv (hT hz) (hX h)

theorem dg_g3_other {E R B : Finset (Sym2 V)}
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hRE : R ⊆ E) (hBE : B ⊆ E) (hBR : Disjoint B R) {i : ℕ} (hi : i < k) {v : V} (hv : v ∉ P i)
    {T : Finset V} (hT : T ⊆ P i) :
    dg (g3 P k E R B) v T + dg R v T + dg B v T = dg E v T := by
  have h1 : dg (g3 P k E R B) v T = dg ((E \ R) \ B) v T := by
    refine dg_eq_of_agree fun z hz => ?_
    unfold g3
    simp only [mem_sdiff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨crossK_subset _ _ _ h1, h2⟩, h3⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨⟨mem_crossK_of hdisjP hi hv (hT hz) h1, h2⟩, h3⟩
  have hBER : B ⊆ E \ R := fun e he => mem_sdiff.2 ⟨hBE he, fun h => disjoint_left.1 hBR he h⟩
  have h2 := dg_sdiff_add hBER v T
  have h3 := dg_sdiff_add hRE v T
  omega

end Helpers

-- the proof is a long elaboration
set_option maxHeartbeats 4000000 in
/-- **Lemma 11.1 for triangles.** -/
theorem lemma111 {δ : ℝ} (hfrac : FracThresholdLE δ) (hδ : 3 / 4 ≤ δ) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (hδε : δ + ε ≤ 1) {k : ℕ} (hk : 64 / ε ≤ k) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ ε / (2 ^ 32 * k)) :
    ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (part : V → Fin 3)
      (n : ℕ) (E G0 R : Finset (Sym2 V)) (P : ℕ → Finset V) (dx : V → ℕ → Fin 3 → ℝ),
      n₀ ≤ n → (∀ j, #(cls part univ j) = n) → (∀ x y, s(x, y) ∈ E → part x ≠ part y) →
      (∀ v j j', j ≠ part v → j' ≠ part v →
        dg E v (cls part univ j) = dg E v (cls part univ j')) →
      (∀ v, ∃ i < k, v ∈ P i) → (∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) →
      (∀ i < k, ∀ j, n / k ≤ #(cls part (P i) j) ∧ #(cls part (P i) j) ≤ n / k + 1) →
      G0 ⊆ E \ crossK P k E → R ⊆ crossK P k E →
      (∀ x, ∀ i < k, ∀ j, dx x i j ≤ #(cls part (P i) j)) →
      (∀ i < k, ∀ x ∈ P i, ∀ j j', j ≠ part x → j' ≠ part x →
        (dg E x (cls part (P i) j) : ℝ) ≤ dg E x (cls part (P i) j') + α * n / k) →
      (∀ i < k, ∀ x (j : Fin 3), j ≠ part x →
        (δ + ε) * #(cls part (P i) j) ≤ dg (E \ G0) x (cls part (P i) j)) →
      (∀ i < k, ∀ x j, (dg R x (cls part (P i) j) : ℝ) ≤ ρ * dx x i j + α * n / k) →
      (∀ i < k, ∀ x y, x ≠ y → ∀ j,
        (codeg R x y (cls part (P i) j) : ℝ) ≤ (ρ ^ 2 + α) * (n / k + 1)) →
      (∀ i < k, ∀ x, x ∉ P i → ∀ j j', j ≠ part x → j' ≠ part x →
        (dg R x (cls part (P i) j) : ℝ) ≤ dg R x (cls part (P i) j') + 3 * α * n / k) →
      (∀ i < k, ∀ x y, x ∉ P i → y ∈ P i → ∀ j, j ≠ part x → j ≠ part y →
        ρ / 2 * dx x i j + ρ / 64 * #(cls part (P i) j) ≤
          dg (E \ G0) y (nbIn R x (cls part (P i) j))) →
      ∃ H ⊆ (E \ G0) \ crossK P k E, HasTriDecomp (crossK P k E ∪ H) ∧
        ∀ v, (edeg H v : ℝ) ≤ 9 * ρ * n := by
  -- the constants
  have hk256 : (256 : ℝ) ≤ k := by
    refine le_trans ?_ hk
    rw [le_div_iff₀ hε]; linarith
  have hk1 : 1 ≤ k := by exact_mod_cast (le_trans (by norm_num) hk256 : (1 : ℝ) ≤ k)
  set kR : ℝ := (k : ℝ) with hkR
  have hk0R : (0 : ℝ) < kR := by linarith
  have hkε2 : 8 / (ε / 2) ≤ kR := by
    refine le_trans ?_ hk
    rw [div_div_eq_mul_div, div_le_div_iff_of_pos_right hε]; norm_num
  have hρε : ρ ≤ ε / 2 ^ 40 := by
    refine hρ.trans ?_
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ ε := hε.le
    have h2 : (2 : ℝ) ^ 40 ≤ 2 ^ 32 * kR := by linarith
    exact mul_le_mul_of_nonneg_left h2 this
  have hρρ : ρ ^ 2 ≤ ρ := by
    have h1 : ρ ≤ 1 := hρε.trans (by linarith)
    nlinarith only [hρ0, h1]
  have hρk : ρ * (2 ^ 32 * kR) ≤ ε := by rwa [le_div_iff₀ (by positivity)] at hρ
  have hρ1 : ρ ≤ 1 / (2 ^ 32 * k) := by
    refine hρ.trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  set γ₂ : ℝ := ρ ^ 2 / (2 ^ 10 * kR) with hγ₂
  have hγ₂0 : 0 < γ₂ := by positivity
  obtain ⟨γ₁₀, hγ₁₀, nB, hBal⟩ := exists_balancing_asymp k hk1 (ε := ε / 2) (γ₂ := γ₂)
    (by positivity) (by linarith) hkε2 hγ₂0
  set γ₁ : ℝ := min γ₁₀ γ₂ with hγ₁
  have hγ₁0 : 0 < γ₁ := lt_min hγ₁₀ hγ₂0
  have hγ₁γ₂ : γ₁ ≤ γ₂ := min_le_right _ _
  have hγ₁γ₁₀ : γ₁ ≤ γ₁₀ := min_le_left _ _
  obtain ⟨α₈, hα₈, n₈, h81⟩ := lemma81 hfrac hδ (ε := ε / 2) (γ := γ₁ / 2) (by positivity)
    (by positivity)
  obtain ⟨nP, hpotE⟩ := pot_estimate hk1 hρ0 hρ1
  set α : ℝ := min (min (α₈ / 8) (γ₁ / 8)) (ρ ^ 2 / 2 ^ 10) with hα
  have hα0 : 0 < α := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have hαα₈ : α ≤ α₈ / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hαγ₁ : α ≤ γ₁ / 8 := (min_le_left _ _).trans (min_le_right _ _)
  have hαρ : α ≤ ρ ^ 2 / 2 ^ 10 := min_le_right _ _
  refine ⟨α, hα0, max (max nB n₈) (max nP (2 ^ 12 * k + ⌈2 ^ 12 / ε⌉₊)),
    fun V _ _ part n E G0 R P dx hn hpart hE3 hEdiv hcov hdisjP hsize hG0 hRX hdx ha hb hc hd he hf =>
      ?_⟩
  classical
  have hnB : nB ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn₈ : n₈ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have hnP : nP ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnbig : 2 ^ 12 * k + ⌈2 ^ 12 / ε⌉₊ ≤ n :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  set nR : ℝ := (n : ℝ) with hnR
  have hnk : 2 ^ 12 * kR ≤ nR := by
    have : ((2 ^ 12 * k : ℕ) : ℝ) ≤ nR := by
      rw [hnR]; exact_mod_cast le_trans (Nat.le_add_right _ _) hnbig
    push_cast at this; linarith
  have hnε : 2 ^ 12 / ε ≤ nR := by
    have h1 := Nat.le_ceil (2 ^ 12 / ε)
    have : ((⌈2 ^ 12 / ε⌉₊ : ℕ) : ℝ) ≤ nR := by
      rw [hnR]; exact_mod_cast le_trans (Nat.le_add_left _ _) hnbig
    linarith
  have hn0R : 0 < nR := by linarith
  set u : ℝ := nR / kR with hu
  have hnu : nR = u * kR := by rw [hu]; field_simp
  have hu4096 : 2 ^ 12 ≤ u := by rw [hu, le_div_iff₀ hk0R]; linarith
  have huε : u ≤ ε * nR / 64 := by
    rw [hu, div_le_iff₀ hk0R]
    have := (div_le_iff₀ hε).1 hk
    have := mul_le_mul_of_nonneg_right this hn0R.le
    linarith
  -- cells
  have hcard_lo : ∀ i < k, ∀ j, u - 1 ≤ (#(cls part (P i) j) : ℝ) := fun i hi j =>
    le_trans (natCast_div_ge n k hk1) (by exact_mod_cast (hsize i hi j).1)
  have hcard_hi : ∀ i < k, ∀ j, (#(cls part (P i) j) : ℝ) ≤ u + 1 := by
    intro i hi j
    have h1 : (#(cls part (P i) j) : ℝ) ≤ ((n / k : ℕ) : ℝ) + 1 := by exact_mod_cast (hsize i hi j).2
    have h2 : ((n / k : ℕ) : ℝ) ≤ u := Nat.cast_div_le
    linarith
  have hdx' : ∀ i < k, ∀ x j, dx x i j ≤ u + 1 := fun i hi x j => (hdx x i hi j).trans (hcard_hi i hi j)
  -- the part of a vertex
  choose ip hip hvp using hcov
  have hipu : ∀ v i, i < k → v ∈ P i → ip v = i := by
    intro v i hi hv
    by_contra h
    exact disjoint_left.1 (hdisjP _ (hip v) i hi h) (hvp v) hv
  have hcov' : ∀ v, ∃ i < k, v ∈ P i := fun v => ⟨ip v, hip v, hvp v⟩
  have hcl : ∀ j, #(cl part j) = n := hpart
  have hdcl : ∀ (X : Finset (Sym2 V)) v j, dcl part X v j = dg X v (cls part univ j) :=
    fun _ _ _ => rfl
  have hne12 : ∀ t : Fin 3, t + 1 ≠ t + 2 := by decide
  have hne1 : ∀ t : Fin 3, t + 1 ≠ t := by decide
  have hne2 : ∀ t : Fin 3, t + 2 ≠ t := by decide
  -- crossing edges at a vertex outside a part
  have hcross : ∀ i < k, ∀ x z, x ∉ P i → z ∈ P i → s(x, z) ∈ crossK P k E ∨ s(x, z) ∉ E :=
    fun i hi x z hx hz => by
      by_cases hxz : s(x, z) ∈ E
      · exact Or.inl (mem_crossK_of hdisjP hi hx hz hxz)
      · exact Or.inr hxz
  -- the graphs `G₁` and `G₂`
  set G1 := E \ G0 with hG1
  set G2 := G1 \ R with hG2
  have hG1E : G1 ⊆ E := sdiff_subset
  have hG2E : G2 ⊆ E := sdiff_subset.trans sdiff_subset
  have hRE : R ⊆ E := hRX.trans (crossK_subset _ _ _)
  have hG23 : ∀ x y, s(x, y) ∈ G2 → part x ≠ part y := fun x y h => hE3 x y (hG2E h)
  have hG2loop : ∀ e ∈ G2, ¬ e.IsDiag := by
    intro e he' hd
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at hd
      subst hd
      exact hG23 a a he' rfl
  -- degrees of `G₂` into cells
  have hG2deg : ∀ i < k, ∀ x (j : Fin 3), j ≠ part x →
      (3 / 4 + ε - ρ) * #(cls part (P i) j) - α * nR / kR ≤ dg G2 x (cls part (P i) j) := by
    intro i hi x j hj
    have h1 := hb i hi x j hj
    have h2 := hc i hi x j
    have h3 : dg G1 x (cls part (P i) j) ≤ dg G2 x (cls part (P i) j) + dg R x (cls part (P i) j) :=
      dg_sdiff_le G1 R x _
    have h4 : (dg G1 x (cls part (P i) j) : ℝ) ≤ dg G2 x (cls part (P i) j) +
        dg R x (cls part (P i) j) := by exact_mod_cast h3
    have h5 := hdx x i hi j
    have h6 : (0 : ℝ) ≤ #(cls part (P i) j) := Nat.cast_nonneg _
    have p1 : 3 / 4 * (#(cls part (P i) j) : ℝ) ≤ δ * #(cls part (P i) j) :=
      mul_le_mul_of_nonneg_right hδ h6
    have p2 : ρ * dx x i j ≤ ρ * #(cls part (P i) j) := mul_le_mul_of_nonneg_left h5 hρ0.le
    linarith
  have hαu : α * nR / kR = α * u := by rw [hu]; ring
  have hαε : α ≤ ε / 2 ^ 10 := hαρ.trans (by
    have : ρ ^ 2 ≤ ρ := hρρ
    have : ρ ^ 2 / 2 ^ 10 ≤ ρ := by linarith
    linarith)
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hun : u ≤ nR := by rw [hu]; exact div_le_self hn0R.le (by linarith)
  -- Step 2: the balancing graph
  have hEG2 : (graphOf G2).edgeFinset = G2 := edgeFinset_graphOf hG2loop
  obtain ⟨B, hBsub, hBdec, hBdeg, hBloc, hBbal⟩ := hBal V (graphOf G2) part P n hnB
    (fun x y h => hG23 x y (graphOf_adj.1 h).1) hpart (cls_univ_eq_biUnion part hcov') hdisjP
    hsize (by
      intro i hi x j hj
      have hsplit := card_filter_add_card_filter_not (s := cls part (P i) j)
        (p := fun w => (graphOf G2).Adj x w)
      have hadj : (cls part (P i) j).filter (fun w => (graphOf G2).Adj x w) =
          nbIn G2 x (cls part (P i) j) := by
        refine filter_congr fun w hw => ?_
        rw [graphOf_adj]
        have hpw := part_of_mem_cls hw
        exact ⟨fun h => h.1, fun h => ⟨h, fun hxw => hj (hxw ▸ hpw)⟩⟩
      rw [hadj] at hsplit
      have h1 := hG2deg i hi x j (Ne.symm hj)
      have h2 := hcard_hi i hi j
      have h3 : (#((cls part (P i) j).filter fun w => ¬ (graphOf G2).Adj x w) : ℝ) +
          dg G2 x (cls part (P i) j) = #(cls part (P i) j) := by
        unfold dg; exact_mod_cast (by omega)
      rw [hαu] at h1
      have h5 : (0 : ℝ) ≤ #(cls part (P i) j) := Nat.cast_nonneg _
      have h7 : (1 / 4 - ε + ρ) * #(cls part (P i) j) ≤ (1 / 4 - ε + ρ) * (u + 1) :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      have h8 : α * u ≤ ε / 2 ^ 10 * u := mul_le_mul_of_nonneg_right hαε hu0
      have h9 : ρ * (u + 1) ≤ ε / 2 ^ 40 * (u + 1) := mul_le_mul_of_nonneg_right hρε (by linarith)
      have h10 : (n : ℝ) / k = u := rfl
      rw [h10]
      have hεu : 0 ≤ ε * u := by positivity
      have hε0 : 0 ≤ ε := hε.le
      linarith)
  have hBG2 : B ⊆ G2 := hEG2 ▸ hBsub
  have hBE : B ⊆ E := hBG2.trans hG2E
  have hBR : Disjoint B R := disjoint_left.2 fun e h1 h2 => (mem_sdiff.1 (hBG2 h1)).2 h2
  have hBG0 : Disjoint B G0 := disjoint_left.2 fun e h1 h2 =>
    (mem_sdiff.1 (mem_sdiff.1 (hBG2 h1)).1).2 h2
  have hB3 : ∀ x y, s(x, y) ∈ B → part x ≠ part y := fun x y h => hE3 x y (hBE h)
  have hBdegR : ∀ v (T : Finset V), (dg B v T : ℝ) ≤ γ₂ * nR := fun v T =>
    le_trans (by exact_mod_cast dg_le_edeg' B v T) (hBdeg v)
  -- Step 3: Lemma 8.1 on `G₃ = G[P] - R - B`
  set G3 := g3 P k E R B with hG3
  have hG3E : G3 ⊆ E := g3_subset
  have hG3X : G3 ⊆ crossK P k E := fun e h => (mem_sdiff.1 (mem_sdiff.1 h).1).1
  have hRown : ∀ v j, dg R v (cls part (P (ip v)) j) = 0 := fun v j =>
    dg_crossK_own hRX (hip v) (hvp v) (cls_subset _ _ _)
  have hG3own : ∀ v j, dg G3 v (cls part (P (ip v)) j) = 0 := fun v j =>
    dg_crossK_own hG3X (hip v) (hvp v) (cls_subset _ _ _)
  -- the degree identity of `G₃`
  have hG3id : ∀ v j, dg G3 v (cls part univ j) + dg R v (cls part univ j) +
      dg B v (cls part univ j) + dg (E \ B) v (cls part (P (ip v)) j) =
        dg E v (cls part univ j) := by
    intro v j
    rw [dg_cls_univ_sum part hcov' hdisjP G3, dg_cls_univ_sum part hcov' hdisjP R,
      dg_cls_univ_sum part hcov' hdisjP B, dg_cls_univ_sum part hcov' hdisjP E]
    have hmem : ip v ∈ range k := mem_range.2 (hip v)
    rw [← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem, ← add_sum_erase _ _ hmem,
      ← add_sum_erase _ _ hmem, hG3own, hRown]
    have hown := dg_sdiff_add hBE v (cls part (P (ip v)) j)
    have hrest : ∑ i ∈ (range k).erase (ip v), dg G3 v (cls part (P i) j) +
        ∑ i ∈ (range k).erase (ip v), dg R v (cls part (P i) j) +
        ∑ i ∈ (range k).erase (ip v), dg B v (cls part (P i) j) =
        ∑ i ∈ (range k).erase (ip v), dg E v (cls part (P i) j) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i hi => ?_
      obtain ⟨hiv, hik⟩ := mem_erase.1 hi
      have hik := mem_range.1 hik
      have hv : v ∉ P i := fun h => hiv (hipu v i hik h).symm
      exact dg_g3_other hdisjP hRE hBE hBR hik hv (cls_subset _ _ _)
    omega
  have hG3idR : ∀ v j, (dg G3 v (cls part univ j) : ℝ) = dg E v (cls part univ j) -
      dg R v (cls part univ j) - dg B v (cls part univ j) -
        dg (E \ B) v (cls part (P (ip v)) j) := by
    intro v j
    have : ((dg G3 v (cls part univ j) + dg R v (cls part univ j) + dg B v (cls part univ j) +
        dg (E \ B) v (cls part (P (ip v)) j) : ℕ) : ℝ) = dg E v (cls part univ j) := by
      exact_mod_cast hG3id v j
    push_cast at this; linarith
  have hRbal : ∀ v j j', j ≠ part v → j' ≠ part v →
      (dg R v (cls part univ j) : ℝ) ≤ dg R v (cls part univ j') + 3 * α * nR := by
    intro v j j' hj hj'
    rw [dg_cls_univ_sum part hcov' hdisjP R, dg_cls_univ_sum part hcov' hdisjP R]
    push_cast
    have : ∑ i ∈ range k, (dg R v (cls part (P i) j) : ℝ) ≤
        ∑ i ∈ range k, ((dg R v (cls part (P i) j') : ℝ) + 3 * α * nR / kR) := by
      refine sum_le_sum fun i hi => ?_
      have hik := mem_range.1 hi
      by_cases hv : v ∈ P i
      · have := hipu v i hik hv
        subst this
        rw [hRown, hRown]; push_cast
        have : 0 ≤ 3 * α * nR / kR := by positivity
        linarith
      · exact he i hik v hv j j' hj hj'
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at this
    have h2 : (k : ℝ) * (3 * α * nR / kR) = 3 * α * nR := by rw [← hkR]; field_simp
    linarith
  have hRsum : ∀ v j, (dg R v (cls part univ j) : ℝ) ≤ ρ * nR + ρ * kR + α * nR := by
    intro v j
    rw [dg_cls_univ_sum part hcov' hdisjP R]
    push_cast
    have : ∑ i ∈ range k, (dg R v (cls part (P i) j) : ℝ) ≤
        ∑ i ∈ range k, (ρ * (u + 1) + α * nR / kR) := sum_le_sum fun i hi => by
      have h1 := hc i (mem_range.1 hi) v j
      have h2 := hdx' i (mem_range.1 hi) v j
      have := mul_le_mul_of_nonneg_left h2 hρ0.le
      linarith
    rw [sum_const, card_range, nsmul_eq_mul] at this
    have h2 : (k : ℝ) * (ρ * (u + 1) + α * nR / kR) = ρ * nR + ρ * kR + α * nR := by
      rw [← hkR, hu]; field_simp
    linarith
  have hEmin : ∀ v j, j ≠ part v → (δ + ε) * nR ≤ dg E v (cls part univ j) := by
    intro v j hj
    rw [dg_cls_univ_sum part hcov' hdisjP E]
    have h1 : (δ + ε) * nR = ∑ i ∈ range k, (δ + ε) * (#(cls part (P i) j) : ℝ) := by
      rw [← mul_sum]
      congr 1
      have := card_cls_univ_sum part hcov' hdisjP j
      rw [hpart j] at this
      rw [hnR]
      exact_mod_cast this
    rw [h1]
    push_cast
    refine sum_le_sum fun i hi => ?_
    have h2 := hb i (mem_range.1 hi) v j hj
    have h3 : (dg G1 v (cls part (P i) j) : ℝ) ≤ dg E v (cls part (P i) j) := by
      exact_mod_cast dg_mono hG1E v _
    linarith
  have hαn : α * nR ≤ ε * nR / 2 ^ 10 := by
    have := mul_le_mul_of_nonneg_right hαε hn0R.le
    linarith
  have hρn : ρ * nR ≤ ε * nR / 2 ^ 40 := by
    have := mul_le_mul_of_nonneg_right hρε hn0R.le
    linarith
  have hγ₂ρ : γ₂ ≤ ρ / 2 ^ 10 := by
    rw [hγ₂, div_le_div_iff₀ (by positivity) (by norm_num)]
    have p2 : ρ ≤ ρ * kR := le_mul_of_one_le_right hρ0.le (by linarith)
    linarith
  have hγ₂n : γ₂ * nR ≤ ρ * nR / 2 ^ 10 := by
    have := mul_le_mul_of_nonneg_right hγ₂ρ hn0R.le
    linarith
  have hρkR : ρ * kR ≤ ε * nR / 2 ^ 40 := by
    have : ρ * kR ≤ ρ * nR := mul_le_mul_of_nonneg_left (by linarith) hρ0.le
    linarith
  have h1n : (1 : ℝ) ≤ ε * nR / 2 ^ 12 := by
    rw [le_div_iff₀ (by norm_num)]
    have := (div_le_iff₀ hε).1 hnε
    linarith
  obtain ⟨G4, hG4sub, hF1, hG4deg⟩ := h81 V part G3 n hn₈ hcl
    (fun x y h => hE3 x y (hG3E h))
    (by
      intro v j j' hj hj'
      rw [hdcl, hdcl, hG3idR, hG3idR]
      have hE : (dg E v (cls part univ j) : ℝ) = dg E v (cls part univ j') := by
        exact_mod_cast hEdiv v j j' hj hj'
      have hB : (dg B v (cls part univ j) : ℝ) = dg B v (cls part univ j') := by
        exact_mod_cast dg_cls_univ_of_hasTriDecomp part hBdec hB3 v hj hj'
      have hown : ((dg (E \ B) v (cls part (P (ip v)) j') + dg B v (cls part (P (ip v)) j') : ℕ) :
          ℝ) = dg E v (cls part (P (ip v)) j') := by exact_mod_cast dg_sdiff_add hBE v _
      have hown' : ((dg (E \ B) v (cls part (P (ip v)) j) + dg B v (cls part (P (ip v)) j) : ℕ) :
          ℝ) = dg E v (cls part (P (ip v)) j) := by exact_mod_cast dg_sdiff_add hBE v _
      push_cast at hown hown'
      have hloc : (dg B v (cls part (P (ip v)) j) : ℝ) = dg B v (cls part (P (ip v)) j') := by
        exact_mod_cast hBloc (ip v) (hip v) v (hvp v) j j' hj hj'
      have ha' := ha (ip v) (hip v) v (hvp v) j' j hj' hj
      have hR := hRbal v j' j hj' hj
      rw [hαu] at ha'
      have h8 : α * u ≤ α * nR := mul_le_mul_of_nonneg_left hun hα0.le
      have h9 : 4 * α * nR ≤ α₈ * nR := by
        have := mul_le_mul_of_nonneg_right hαα₈ hn0R.le
        have : 0 ≤ α₈ * nR := by positivity
        linarith
      linarith)
    (by
      intro v j hj
      rw [hdcl, hG3idR]
      have h2 := hEmin v j hj
      have h3 := hRsum v j
      have h4 := hBdegR v (cls part univ j)
      have h5 : (dg (E \ B) v (cls part (P (ip v)) j) : ℝ) ≤ u + 1 :=
        le_trans (by exact_mod_cast dg_le_card _ _ _) (hcard_hi (ip v) (hip v) j)
      have h6 : ρ * nR / 2 ^ 10 ≤ ε * nR / 2 ^ 40 := by linarith
      linarith)
  have hG4G3 : G4 ⊆ G3 := hG4sub
  have hG4degR : ∀ v (T : Finset V), (dg G4 v T : ℝ) ≤ γ₁ / 2 * nR := fun v T =>
    le_trans (by exact_mod_cast dg_le_edeg' G4 v T) (hG4deg v)
  have hRG4 : Disjoint R G4 := disjoint_left.2 fun e h1 h2 =>
    (mem_sdiff.1 (mem_sdiff.1 (hG4G3 h2)).1).2 h1
  -- Step 4: the balancing of `G₅`
  set G5 := g5 P k E R B G4 with hG5
  have hG5cross : ∀ i < k, ∀ v, v ∉ P i → ∀ j, dg G5 v (cls part (P i) j) =
      dg R v (cls part (P i) j) + dg G4 v (cls part (P i) j) := by
    intro i hi v hv j
    rw [← dg_union_of_disjoint hRG4]
    refine dg_eq_of_agree fun z hz => ?_
    rw [mem_g5_cross hRX hBR hG4G3 (hcross i hi v z hv (cls_subset _ _ _ hz)), mem_union]
  have hG5in : ∀ i < k, ∀ v ∈ P i, ∀ j, dg G5 v (cls part (P i) j) + dg B v (cls part (P i) j) =
      dg E v (cls part (P i) j) := by
    intro i hi v hv j
    have : dg G5 v (cls part (P i) j) = dg (E \ B) v (cls part (P i) j) :=
      dg_eq_of_agree fun z hz => by
        rw [mem_g5_inside (not_mem_crossK_of hi hv (cls_subset _ _ _ hz)), mem_sdiff]
    rw [this]; exact dg_sdiff_add hBE v _
  have hF1E : G3 \ G4 ⊆ E := sdiff_subset.trans hG3E
  have hF13 : ∀ x y, s(x, y) ∈ G3 \ G4 → part x ≠ part y := fun x y h => hE3 x y (hF1E h)
  have hBF : B ⊆ E \ (G3 \ G4) := fun e he =>
    mem_sdiff.2 ⟨hBE he, fun h => (mem_sdiff.1 (mem_sdiff.1 h).1).2 he⟩
  obtain ⟨B', hB', hF2, hbal5⟩ := hBbal G5 (disjoint_left.2 fun e h1 h2 => (mem_sdiff.1 h1).2 h2)
    (by
      intro v j j' hj hj'
      have h1 : dg G5 v (cls part univ j) + dg B v (cls part univ j) =
          dg (E \ (G3 \ G4)) v (cls part univ j) := dg_sdiff_add hBF v _
      have h1' : dg G5 v (cls part univ j') + dg B v (cls part univ j') =
          dg (E \ (G3 \ G4)) v (cls part univ j') := dg_sdiff_add hBF v _
      have h2 := dg_sdiff_add hF1E v (cls part univ j)
      have h2' := dg_sdiff_add hF1E v (cls part univ j')
      have hE := hEdiv v j j' hj hj'
      have hB := dg_cls_univ_of_hasTriDecomp part hBdec hB3 v hj hj'
      have hF := dg_cls_univ_of_hasTriDecomp part hF1 hF13 v hj hj'
      omega)
    (by
      intro i v j j' hj hj'
      have hik := i.isLt
      have hγ₁n : γ₁ * nR ≤ γ₁₀ * nR := mul_le_mul_of_nonneg_right hγ₁γ₁₀ hn0R.le
      have hαu' : α * u ≤ γ₁ * nR / 8 := by
        have := mul_le_mul_of_nonneg_left hun hα0.le
        have := mul_le_mul_of_nonneg_right hαγ₁ hn0R.le
        linarith
      by_cases hv : v ∈ P i
      · have h1 := hG5in i hik v hv j
        have h2 := hG5in i hik v hv j'
        have hloc := hBloc i hik v hv j j' hj hj'
        have ha' := ha i hik v hv j j' hj hj'
        rw [hαu] at ha'
        have e1 : (dg G5 v (cls part (P i) j) : ℝ) + dg B v (cls part (P i) j) =
            dg E v (cls part (P i) j) := by exact_mod_cast h1
        have e2 : (dg G5 v (cls part (P i) j') : ℝ) + dg B v (cls part (P i) j') =
            dg E v (cls part (P i) j') := by exact_mod_cast h2
        have e3 : (dg B v (cls part (P i) j) : ℝ) = dg B v (cls part (P i) j') := by
          exact_mod_cast hloc
        have : 0 ≤ γ₁ * nR := by positivity
        linarith
      · rw [hG5cross i hik v hv j, hG5cross i hik v hv j']
        push_cast
        have h1 := he i hik v hv j j' hj hj'
        rw [show 3 * α * nR / kR = 3 * (α * u) by rw [hu]; ring] at h1
        have h2 := hG4degR v (cls part (P i) j)
        have h3 : (0 : ℝ) ≤ dg G4 v (cls part (P i) j') := Nat.cast_nonneg _
        linarith)
  -- Step 5: Corollary 9.4 on `G₆ = (G₅ ∪ B') - G₀`
  set G6 := g6 P k E G0 R B B' G4 with hG6
  have hG6E : G6 ⊆ E := g6_subset hB' hBE
  have hG63 : ∀ x y, s(x, y) ∈ G6 → part x ≠ part y := fun x y h => hE3 x y (hG6E h)
  have hG6cross : ∀ i < k, ∀ x z, x ∉ P i → z ∈ P i →
      (s(x, z) ∈ G6 ↔ s(x, z) ∈ R ∨ s(x, z) ∈ G4 ∨ s(x, z) ∈ B') := fun i hi x z hx hz =>
    mem_g6_cross hRX hG0 hBR hBE hB' hG4G3 (hcross i hi x z hx hz)
  have hG6in : ∀ i < k, ∀ y z, y ∈ P i → z ∈ P i → (s(y, z) ∈ G6 ↔
      s(y, z) ∉ G0 ∧ ((s(y, z) ∈ E ∧ s(y, z) ∉ B) ∨ s(y, z) ∈ B')) := fun i hi y z hy hz =>
    mem_g6_inside (not_mem_crossK_of hi hy hz)
  have hbefore : ∀ i < k, ∀ x ∈ before P i, ∃ a < i, x ∈ P a ∧ x ∉ P i := by
    intro i hi x hx
    obtain ⟨a, ha', hxa⟩ := mem_before.1 hx
    exact ⟨a, ha', hxa, fun h => disjoint_left.1 (hdisjP a (by omega) i hi (by omega)) hxa h⟩
  -- the degrees of `G₆` from outside a part
  have hG6out : ∀ i < k, ∀ x, x ∉ P i → ∀ T ⊆ P i,
      dg G6 x T ≤ dg R x T + dg G4 x T + dg B x T := by
    intro i hi x hx T hT
    unfold dg
    refine (card_le_card ?_).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    intro z hz
    obtain ⟨hzT, he'⟩ := mem_nbIn.1 hz
    rcases (hG6cross i hi x z hx (hT hzT)).1 he' with h | h | h
    · exact mem_union_left _ (mem_union_left _ (mem_nbIn.2 ⟨hzT, h⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_nbIn.2 ⟨hzT, h⟩))
    · exact mem_union_right _ (mem_nbIn.2 ⟨hzT, hB' h⟩)
  set sm : ℕ := ⌊ρ * u / 2 ^ 9⌋₊ with hsm
  set Db : ℕ := ⌊4 * ρ * nR⌋₊ with hDb
  have hsm_hi : (sm : ℝ) ≤ ρ * u / 2 ^ 9 := Nat.floor_le (by positivity)
  have hsm_lo : ρ * u / 2 ^ 9 < (sm : ℝ) + 1 := Nat.lt_floor_add_one _
  have hγ₂u : γ₂ * nR = ρ ^ 2 * u / 2 ^ 10 := by rw [hγ₂, hu]; field_simp
  have hρ1' : ρ ≤ 1 := by linarith
  have hρ2u : ρ ^ 2 * u ≤ ρ * u := by
    have : ρ ^ 2 ≤ ρ := hρρ
    exact mul_le_mul_of_nonneg_right this hu0
  have hback : ∀ i < k, ∀ y ∈ P i, dg G6 y (before P i) ≤ Db := by
    intro i hi y hy
    refine Nat.le_floor ?_
    have hsub : nbIn G6 y (before P i) ⊆ nbIn R y univ ∪ nbIn G4 y univ ∪ nbIn B y univ := by
      intro z hz
      obtain ⟨hzb, he'⟩ := mem_nbIn.1 hz
      obtain ⟨a, hai, hza, hzi⟩ := hbefore i hi z hzb
      rw [Sym2.eq_swap] at he'
      rcases (hG6cross i hi z y hzi hy).1 he' with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_nbIn.2 ⟨mem_univ _, by rwa [Sym2.eq_swap]⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_nbIn.2 ⟨mem_univ _, by rwa [Sym2.eq_swap]⟩))
      · exact mem_union_right _ (mem_nbIn.2 ⟨mem_univ _, by rw [Sym2.eq_swap]; exact hB' h⟩)
    have h1 : dg G6 y (before P i) ≤ dg R y univ + dg G4 y univ + dg B y univ := by
      unfold dg
      exact (card_le_card hsub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
    have h2 : (dg R y univ : ℝ) ≤ 3 * (ρ * nR + ρ * kR + α * nR) := by
      have h3 := dg_P_le_sum part R y univ
      have h4 : (dg R y univ : ℝ) ≤ ∑ j : Fin 3, (dg R y (cls part univ j) : ℝ) := by
        exact_mod_cast h3
      have h5 : ∑ j : Fin 3, (dg R y (cls part univ j) : ℝ) ≤
          ∑ _j : Fin 3, (ρ * nR + ρ * kR + α * nR) := sum_le_sum fun j _ => hRsum y j
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
      push_cast at h5
      linarith
    have h6 : (dg G6 y (before P i) : ℝ) ≤ dg R y univ + dg G4 y univ + dg B y univ := by
      exact_mod_cast h1
    have h7 := hG4degR y univ
    have h8 := hBdegR y univ
    have h9 : ρ * kR ≤ ρ * nR / 2 ^ 12 := by
      rw [le_div_iff₀ (by norm_num)]
      have := mul_le_mul_of_nonneg_left hnk hρ0.le
      linarith
    have h10 : α * nR ≤ ρ * nR / 2 ^ 10 := by
      have h1 : α ≤ ρ / 2 ^ 10 := hαρ.trans (by
        have : ρ ^ 2 ≤ ρ := hρρ
        linarith)
      have := mul_le_mul_of_nonneg_right h1 hn0R.le
      linarith
    have h11 : γ₁ * nR ≤ γ₂ * nR := mul_le_mul_of_nonneg_right hγ₁γ₂ hn0R.le
    linarith
  obtain ⟨M, hM, hF3, hMdeg⟩ := cor94_bounds part (H := G6) (P := P) (k := k) (s := sm) (D := Db)
    (q := 2 ^ 11 * ρ) (by positivity) hG63 hdisjP
    (by
      intro i hi x hx j j' hj hj'
      obtain ⟨a, hai, hxa, hxi⟩ := hbefore i hi x hx
      have hag : ∀ c : Fin 3, dg G6 x (cls part (P i) c) = dg (G5 ∪ B') x (cls part (P i) c) := by
        intro c
        refine dg_eq_of_agree fun z hz => ?_
        have hzP := cls_subset _ _ _ hz
        constructor
        · intro h; exact (mem_sdiff.1 h).1
        · intro h
          refine mem_sdiff.2 ⟨h, fun h0 => ?_⟩
          rcases hcross i hi x z hxi hzP with hX | hX
          · exact (mem_sdiff.1 (hG0 h0)).2 hX
          · exact hX (mem_sdiff.1 (hG0 h0)).1
      rw [hag, hag]
      exact hbal5 a (by omega) i hi hai x hxa j j' hj hj')
    (by
      intro i hi x hx j hjx y hy hjy
      obtain ⟨a, hai, hxa, hxi⟩ := hbefore i hi x hx
      have hyi : y ∈ P i := (mem_nbIn.1 hy).1
      set c := cls part (P i) j with hc'
      have hcP : c ⊆ P i := cls_subset _ _ _
      -- upper bound for the apex degree
      have hup := hG6out i hi x hxi c hcP
      have hup' : (dg G6 x c : ℝ) ≤ dg R x c + dg G4 x c + dg B x c := by exact_mod_cast hup
      -- lower bound for the link degree
      have hRsub : nbIn R x c ⊆ nbIn G6 x c := fun z hz =>
        mem_nbIn.2 ⟨(mem_nbIn.1 hz).1, (hG6cross i hi x z hxi (hcP (mem_nbIn.1 hz).1)).2
          (Or.inl (mem_nbIn.1 hz).2)⟩
      have hlow1 := dg_mono_right G6 y hRsub
      have hlow2 : dg G1 y (nbIn R x c) ≤ dg G6 y (nbIn R x c) + dg B y (nbIn R x c) := by
        unfold dg
        refine (card_le_card ?_).trans (card_union_le _ _)
        intro z hz
        obtain ⟨hzN, he'⟩ := mem_nbIn.1 hz
        have hzP : z ∈ P i := hcP (mem_nbIn.1 hzN).1
        by_cases hzB : s(y, z) ∈ B
        · exact mem_union_right _ (mem_nbIn.2 ⟨hzN, hzB⟩)
        · refine mem_union_left _ (mem_nbIn.2 ⟨hzN, (hG6in i hi y z hyi hzP).2
            ⟨(mem_sdiff.1 he').2, Or.inl ⟨(mem_sdiff.1 he').1, hzB⟩⟩⟩)
      have hfx := hf i hi x y hxi hyi j hjx (Ne.symm hjy)
      have hcx := hc i hi x j
      rw [hαu] at hcx
      have hG4x := hG4degR x c
      have hBx := hBdegR x c
      have hBy := hBdegR y (nbIn R x c)
      have hcard := hcard_lo i hi j
      have hl1 : (dg G6 y (nbIn R x c) : ℝ) ≤ dg G6 y (nbIn G6 x c) := by exact_mod_cast hlow1
      have hl2 : (dg G1 y (nbIn R x c) : ℝ) ≤ dg G6 y (nbIn R x c) + dg B y (nbIn R x c) := by
        exact_mod_cast hlow2
      have hαu2 : α * u ≤ ρ * u / 2 ^ 10 := by
        have h1 : α ≤ ρ / 2 ^ 10 := hαρ.trans (by
          have : ρ ^ 2 ≤ ρ := hρρ
          linarith)
        have := mul_le_mul_of_nonneg_right h1 hu0
        linarith
      have hγ₁u : γ₁ / 2 * nR ≤ ρ * u / 2 ^ 11 := by
        have h1 : γ₁ * nR ≤ γ₂ * nR := mul_le_mul_of_nonneg_right hγ₁γ₂ hn0R.le
        linarith
      have hreal : (dg G6 x c : ℝ) + 4 * sm < 2 * dg G6 y (nbIn G6 x c) := by
        have hρc : ρ * (u - 1) ≤ ρ * #(cls part (P i) j) := mul_le_mul_of_nonneg_left hcard hρ0.le
        have hρu : ρ * 2 ^ 12 ≤ ρ * u := mul_le_mul_of_nonneg_left hu4096 hρ0.le
        have hfx' : ρ / 2 * dx x i j + ρ / 64 * #(cls part (P i) j) ≤ dg G1 y (nbIn R x c) := hfx
        linarith
      exact_mod_cast hreal)
    (by
      intro i hi x hx x' hx' hxx'
      obtain ⟨a, hai, hxa, hxi⟩ := hbefore i hi x hx
      obtain ⟨a', hai', hxa', hxi'⟩ := hbefore i hi x' hx'
      -- common neighbours
      have hsub : nbIn G6 x (P i) ∩ nbIn G6 x' (P i) ⊆ (nbIn R x (P i) ∩ nbIn R x' (P i)) ∪
          (nbIn G4 x (P i) ∪ nbIn B x (P i)) ∪ (nbIn G4 x' (P i) ∪ nbIn B x' (P i)) := by
        intro z hz
        obtain ⟨h1, h2⟩ := mem_inter.1 hz
        obtain ⟨hzP, he1⟩ := mem_nbIn.1 h1
        obtain ⟨-, he2⟩ := mem_nbIn.1 h2
        rcases (hG6cross i hi x z hxi hzP).1 he1 with r1 | r1 | r1
        · rcases (hG6cross i hi x' z hxi' hzP).1 he2 with r2 | r2 | r2
          · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨mem_nbIn.2 ⟨hzP, r1⟩,
              mem_nbIn.2 ⟨hzP, r2⟩⟩))
          · exact mem_union_right _ (mem_union_left _ (mem_nbIn.2 ⟨hzP, r2⟩))
          · exact mem_union_right _ (mem_union_right _ (mem_nbIn.2 ⟨hzP, hB' r2⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_union_left _ (mem_nbIn.2 ⟨hzP, r1⟩)))
        · exact mem_union_left _ (mem_union_right _ (mem_union_right _ (mem_nbIn.2 ⟨hzP, hB' r1⟩)))
      have hcd : codeg G6 x x' (P i) ≤ codeg R x x' (P i) + (dg G4 x (P i) + dg B x (P i)) +
          (dg G4 x' (P i) + dg B x' (P i)) := by
        unfold codeg dg
        refine (card_le_card hsub).trans ?_
        refine (card_union_le _ _).trans (Nat.add_le_add ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_union_le _ _) _)) (card_union_le _ _))
      have hcdR : (codeg R x x' (P i) : ℝ) ≤ 3 * ((ρ ^ 2 + α) * (u + 1)) := by
        have h1 := codeg_P_le_sum part R x x' (P i)
        have h2 : (codeg R x x' (P i) : ℝ) ≤ ∑ j : Fin 3, (codeg R x x' (cls part (P i) j) : ℝ) := by
          exact_mod_cast h1
        have h3 : ∑ j : Fin 3, (codeg R x x' (cls part (P i) j) : ℝ) ≤
            ∑ _j : Fin 3, (ρ ^ 2 + α) * (u + 1) := sum_le_sum fun j _ => hd i hi x x' hxx' j
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
        push_cast at h3
        linarith
      have hcdR' : (codeg G6 x x' (P i) : ℝ) ≤ 3 * ((ρ ^ 2 + α) * (u + 1)) +
          (γ₁ / 2 * nR + γ₂ * nR) + (γ₁ / 2 * nR + γ₂ * nR) := by
        have : (codeg G6 x x' (P i) : ℝ) ≤ codeg R x x' (P i) + (dg G4 x (P i) + dg B x (P i)) +
            (dg G4 x' (P i) + dg B x' (P i)) := by exact_mod_cast hcd
        have := hG4degR x (P i); have := hBdegR x (P i)
        have := hG4degR x' (P i); have := hBdegR x' (P i)
        linarith
      have hqs : 4 * ρ ^ 2 * u ≤ 2 ^ 11 * ρ * ((sm : ℝ) + 1) := by
        have := mul_le_mul_of_nonneg_left hsm_lo.le (by positivity : (0 : ℝ) ≤ 2 ^ 11 * ρ)
        have e : 2 ^ 11 * ρ * (ρ * u / 2 ^ 9) = 4 * ρ ^ 2 * u := by ring
        linarith
      have hγ₁γ : γ₁ / 2 * nR ≤ γ₂ * nR / 2 := by
        have := mul_le_mul_of_nonneg_right hγ₁γ₂ hn0R.le
        linarith
      have hα2 : α * (u + 1) ≤ ρ ^ 2 * (u + 1) / 2 ^ 10 := by
        have := mul_le_mul_of_nonneg_right hαρ (by linarith : (0 : ℝ) ≤ u + 1)
        linarith
      have hρu : ρ ^ 2 * 8 ≤ ρ ^ 2 * u := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hρ2 : 0 ≤ ρ ^ 2 := by positivity
      linarith)
    hback
    (by
      intro i hi
      have hcard : Fintype.card V = 3 * n := card_univ_of_cl hcl
      have ha1 : (#(before P i) : ℝ) ≤ 3 * nR := by
        have : #(before P i) ≤ 3 * n := hcard ▸ card_le_univ _
        rw [hnR]; exact_mod_cast this
      have hb1 : (#(P i) : ℝ) ≤ 3 * nR := by
        have : #(P i) ≤ 3 * n := hcard ▸ card_le_univ _
        rw [hnR]; exact_mod_cast this
      refine hpotE n hnP _ _ Db sm (Nat.cast_nonneg _) ha1 (Nat.cast_nonneg _) hb1
        (Nat.floor_le (by positivity)) ?_
      have : ρ * nR / (2 ^ 9 * kR) = ρ * u / 2 ^ 9 := by rw [hu]; ring
      rw [← hkR, this]
      exact hsm_lo.le)
  -- Step 6: the decomposition
  obtain ⟨hHsub, hHdec⟩ := assemble111 hRX hG0 hBR hBE hBG0 hB' hG4G3 hcov' hdisjP hF1 hF2 hM hF3
  refine ⟨_, hHsub, hHdec, fun v => ?_⟩
  have hM3 : ∀ i < k, ∀ x y, s(x, y) ∈ M i → part x ≠ part y := fun i hi x y h =>
    hG63 x y ((hM i hi).1 h)
  have hMv : edeg ((range k).biUnion M) v ≤ edeg (M (ip v)) v := by
    unfold edeg
    refine card_le_card fun e he => ?_
    obtain ⟨he1, hve⟩ := mem_filter.1 he
    obtain ⟨i, hi, hei⟩ := mem_biUnion.1 he1
    have hi := mem_range.1 hi
    have := hipu v i hi ((hM i hi).2 e hei v hve)
    subst this
    exact mem_filter.2 ⟨hei, hve⟩
  have hMd : (edeg (M (ip v)) v : ℝ) ≤ 2 * Db := by
    rw [edeg_eq_dcl part (hM3 (ip v) (hip v)) v, hdcl, hdcl]
    have h1 := hMdeg (ip v) (hip v) v (cls part univ (part v + 1))
    have h2 := hMdeg (ip v) (hip v) v (cls part univ (part v + 2))
    have h3 := hback (ip v) (hip v) v (hvp v)
    have : dg (M (ip v)) v (cls part univ (part v + 1)) + dg (M (ip v)) v (cls part univ (part v + 2))
        ≤ 2 * Db := by omega
    exact_mod_cast this
  have hH1 : edeg ((B \ B') \ crossK P k E) v ≤ edeg B v :=
    edeg_mono (sdiff_subset.trans sdiff_subset) v
  have hU := edeg_union_le ((B \ B') \ crossK P k E) ((range k).biUnion M) v
  have hDbR : (Db : ℝ) ≤ 4 * ρ * nR := Nat.floor_le (by positivity)
  have hBv := hBdeg v
  have h1 : (edeg ((B \ B') \ crossK P k E ∪ (range k).biUnion M) v : ℝ) ≤
      edeg B v + edeg (M (ip v)) v := by exact_mod_cast (by omega)
  have h2 : γ₂ * nR ≤ ρ * nR := by linarith
  linarith

end BKLOT
