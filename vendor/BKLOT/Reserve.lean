/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Vendor.FiniteBernoulli
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Random sparse reserve graphs (towards Proposition 7.3 and Lemma 7.4 of BKLOT)

Keep every edge of a graph `G` on a vertex set `S` (`n = |S|`) independently with probability
`ρ`. For a family `𝒯` of at most `K n²` test sets and every pair of vertices `x, y ∈ S`, the
resulting subgraph `R` has, up to `γ n`,

* `d_R(x, T) ≈ ρ d_G(x, T)` (both sides),
* `d_R({x, y}, T) ≤ ρ² d_G({x, y}, T)` (`x ≠ y`),
* `d_H(y, N_R(x, T)) ≈ ρ d_H(y, N_G(x, T))` for a further graph `H` (both sides),

for every `T ∈ 𝒯`, with positive probability as soon as `n > 600·16⁵ (K + 1)/γ¹⁰`. Each quantity
counts the blocks of edges (one edge for a degree, two for a codegree) that fall into the sample,
so the Chernoff–Hoeffding bounds of `BKLO.Bern` (vendored in `BKLOT/Vendor/FiniteBernoulli.lean`)
bound each failure probability by `exp(-γ² n / 16)`, and a union bound over the `≤ 5 (K + 1) n⁴`
events leaves a good sample. The argument and its block bookkeeping follow the author's proof of
the non-partite version (`BKLO.lemma72K3'_holds`).
-/

@[expose] public section

open Finset BKLO.Bern

namespace BKLOT

variable {V : Type*} [DecidableEq V]

/-- `N_E(x, T)`: the neighbours of `x` in `T`. -/
def nbIn (E : Finset (Sym2 V)) (x : V) (T : Finset V) : Finset V := T.filter fun z => s(x, z) ∈ E

/-- `d_E(x, T)`. -/
def dg (E : Finset (Sym2 V)) (x : V) (T : Finset V) : ℕ := #(nbIn E x T)

/-- `d_E({x, y}, T)`. -/
def codeg (E : Finset (Sym2 V)) (x y : V) (T : Finset V) : ℕ := #(nbIn E x T ∩ nbIn E y T)

theorem mem_nbIn {E : Finset (Sym2 V)} {x z : V} {T : Finset V} :
    z ∈ nbIn E x T ↔ z ∈ T ∧ s(x, z) ∈ E := mem_filter

theorem nbIn_subset (E : Finset (Sym2 V)) (x : V) (T : Finset V) : nbIn E x T ⊆ T :=
  filter_subset _ _

/-! ### Blocks -/

/-- The one-edge block `{xz}`. -/
def blk1 (x : V) : V → Finset (Sym2 V) := fun z => {s(x, z)}

/-- The two-edge block `{xz, yz}`. -/
def blk2 (x y : V) : V → Finset (Sym2 V) := fun z => {s(x, z), s(y, z)}

theorem blk1_subset {G : Finset (Sym2 V)} {x : V} {T : Finset V} :
    ∀ z ∈ nbIn G x T, blk1 x z ⊆ G := fun z hz => by
  simp only [blk1, singleton_subset_iff]
  exact (mem_nbIn.1 hz).2

omit [DecidableEq V] in
theorem blk1_disj (x : V) : ∀ z z' : V, z ≠ z' → Disjoint (blk1 x z) (blk1 x z') := by
  intro z z' hne
  simp only [blk1, disjoint_singleton, ne_eq, Sym2.eq_iff]
  rintro (⟨-, h⟩ | ⟨h1, h2⟩)
  · exact hne h
  · exact hne (h2.trans h1)

theorem blk2_card {x y : V} (hxy : x ≠ y) (z : V) : #(blk2 x y z) = 2 := by
  have hnm : s(x, z) ∉ ({s(y, z)} : Finset (Sym2 V)) := by
    simp only [mem_singleton, Sym2.eq_iff]
    rintro (⟨h, -⟩ | ⟨h1, h2⟩)
    · exact hxy h
    · exact hxy (h1.trans h2)
  simp only [blk2]
  rw [card_insert_of_notMem hnm, card_singleton]

theorem blk2_disj {x y : V} (hxy : x ≠ y) {z z' : V} (hzx : z ≠ x) (hzy : z ≠ y) (hz'x : z' ≠ x)
    (hz'y : z' ≠ y) (hne : z ≠ z') : Disjoint (blk2 x y z) (blk2 x y z') := by
  rw [disjoint_left]
  intro e he he'
  simp only [blk2, mem_insert, mem_singleton] at he he'
  rcases he with rfl | rfl <;> rcases he' with h | h <;>
      rw [Sym2.eq_iff] at h <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst_vars <;> simp_all

/-- The index set of the codegree blocks. -/
def codIdx (G : Finset (Sym2 V)) (x y : V) (T : Finset V) : Finset V :=
  ((nbIn G x T ∩ nbIn G y T).erase x).erase y

theorem mem_codIdx {G : Finset (Sym2 V)} {x y z : V} {T : Finset V} :
    z ∈ codIdx G x y T ↔ z ≠ y ∧ z ≠ x ∧ z ∈ T ∧ s(x, z) ∈ G ∧ s(y, z) ∈ G := by
  simp only [codIdx, mem_erase, mem_inter, mem_nbIn]
  tauto

theorem codIdx_subset {G : Finset (Sym2 V)} (x y : V) (T : Finset V) : codIdx G x y T ⊆ T :=
  fun _ hz => (mem_codIdx.1 hz).2.2.1

theorem blk2_subset {G : Finset (Sym2 V)} {x y : V} {T : Finset V} :
    ∀ z ∈ codIdx G x y T, blk2 x y z ⊆ G := by
  intro z hz
  rw [mem_codIdx] at hz
  simp only [blk2, insert_subset_iff, singleton_subset_iff]
  exact ⟨hz.2.2.2.1, hz.2.2.2.2⟩

theorem blockCount_blk1 {A G : Finset (Sym2 V)} (hA : A ⊆ G) (x : V) (T : Finset V) :
    blockCount (nbIn G x T) (blk1 x) A = dg A x T := by
  unfold blockCount dg
  congr 1
  ext z
  simp only [mem_filter, mem_nbIn, blk1, singleton_subset_iff]
  constructor
  · rintro ⟨⟨hz, _⟩, hmem⟩; exact ⟨hz, hmem⟩
  · rintro ⟨hz, hmem⟩; exact ⟨⟨hz, hA hmem⟩, hmem⟩

omit [DecidableEq V] in
theorem blockMean_blk1 (ρ : ℝ) (K : Finset V) (x : V) :
    blockMean ρ K (blk1 x) = ρ * (#K : ℝ) := by
  unfold blockMean blk1
  simp [mul_comm]

theorem blockCount_blk1_H {A G H : Finset (Sym2 V)} (hA : A ⊆ G) (x y : V) (T : Finset V) :
    blockCount (nbIn H y (nbIn G x T)) (blk1 x) A = dg H y (nbIn A x T) := by
  unfold blockCount dg
  congr 1
  ext z
  simp only [mem_filter, mem_nbIn, blk1, singleton_subset_iff]
  constructor
  · rintro ⟨⟨⟨hz, _⟩, hH⟩, hmem⟩; exact ⟨⟨hz, hmem⟩, hH⟩
  · rintro ⟨⟨hz, hmem⟩, hH⟩; exact ⟨⟨⟨hz, hA hmem⟩, hH⟩, hmem⟩

theorem codeg_le_blockCount {A G : Finset (Sym2 V)} (hA : A ⊆ G) (x y : V) (T : Finset V) :
    codeg A x y T ≤ blockCount (codIdx G x y T) (blk2 x y) A + 2 := by
  set U := nbIn A x T ∩ nbIn A y T with hU
  have hsub : (U.erase x).erase y ⊆ (codIdx G x y T).filter (fun z => blk2 x y z ⊆ A) := by
    intro z hz
    simp only [mem_erase] at hz
    obtain ⟨hzy, hzx, hzU⟩ := hz
    rw [hU, mem_inter, mem_nbIn, mem_nbIn] at hzU
    refine mem_filter.2 ⟨mem_codIdx.2 ⟨hzy, hzx, hzU.1.1, hA hzU.1.2, hA hzU.2.2⟩, ?_⟩
    simp only [blk2, insert_subset_iff, singleton_subset_iff]
    exact ⟨hzU.1.2, hzU.2.2⟩
  have h1 : #((U.erase x).erase y) ≤ blockCount (codIdx G x y T) (blk2 x y) A := card_le_card hsub
  have h2 : #U - 1 ≤ #(U.erase x) := pred_card_le_card_erase
  have h3 : #(U.erase x) - 1 ≤ #((U.erase x).erase y) := pred_card_le_card_erase
  have h4 : codeg A x y T = #U := rfl
  omega

theorem blockMean_blk2 {ρ : ℝ} {G : Finset (Sym2 V)} {x y : V} (hxy : x ≠ y) (T : Finset V) :
    blockMean ρ (codIdx G x y T) (blk2 x y) ≤ ρ ^ 2 * (codeg G x y T : ℝ) := by
  have hcard : ∀ z ∈ codIdx G x y T, ρ ^ #(blk2 x y z) = ρ ^ 2 := by
    intro z _; rw [blk2_card hxy]
  rw [blockMean, sum_congr rfl hcard, sum_const, nsmul_eq_mul]
  have hsub : codIdx G x y T ⊆ nbIn G x T ∩ nbIn G y T :=
    (erase_subset _ _).trans (erase_subset _ _)
  have hle : (#(codIdx G x y T) : ℝ) ≤ (codeg G x y T : ℝ) := by
    exact_mod_cast card_le_card hsub
  nlinarith [sq_nonneg ρ]

/-! ### The five bad events -/

section Events

variable {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (G H : Finset (Sym2 V)) (x y : V) (T : Finset V)
  {t m : ℝ} (hm0 : 0 < m) (hT : (#T : ℝ) ≤ m) (ht : 0 < t) {Bad : Finset (Finset (Sym2 V))}
  (hsub : Bad ⊆ G.powerset)
include hρ0 hρ1 hm0 hT ht hsub

theorem sum_bad_dg_up (hbad : ∀ A ∈ Bad, ρ * (dg G x T : ℝ) + t < (dg A x T : ℝ)) :
    ∑ A ∈ Bad, wt ρ G A ≤ Real.exp (-(t ^ 2 / (4 * m))) := by
  refine tail_upper ρ hρ0 hρ1 (K := nbIn G x T) (B := blk1 x) blk1_subset
    (fun z _ z' _ hne => blk1_disj x z z' hne) hm0 ?_ ht hsub fun A hA => ?_
  · exact le_trans (by exact_mod_cast card_le_card (nbIn_subset G x T)) hT
  · rw [blockMean_blk1, blockCount_blk1 (mem_powerset.1 (hsub hA))]
    exact (hbad A hA).le

theorem sum_bad_dg_low (hbad : ∀ A ∈ Bad, (dg A x T : ℝ) < ρ * (dg G x T : ℝ) - t) :
    ∑ A ∈ Bad, wt ρ G A ≤ Real.exp (-(t ^ 2 / (4 * m))) := by
  refine tail_lower ρ hρ0 hρ1 (K := nbIn G x T) (B := blk1 x) blk1_subset
    (fun z _ z' _ hne => blk1_disj x z z' hne) hm0 ?_ ht hsub fun A hA => ?_
  · exact le_trans (by exact_mod_cast card_le_card (nbIn_subset G x T)) hT
  · rw [blockMean_blk1, blockCount_blk1 (mem_powerset.1 (hsub hA))]
    exact (hbad A hA).le

theorem sum_bad_codeg {hxy : x ≠ y}
    (hbad : ∀ A ∈ Bad, ρ ^ 2 * (codeg G x y T : ℝ) + t + 2 < (codeg A x y T : ℝ)) :
    ∑ A ∈ Bad, wt ρ G A ≤ Real.exp (-(t ^ 2 / (4 * m))) := by
  refine tail_upper ρ hρ0 hρ1 (K := codIdx G x y T) (B := blk2 x y) blk2_subset ?_ hm0 ?_ ht hsub
    fun A hA => ?_
  · intro z hz z' hz' hne
    rw [mem_codIdx] at hz hz'
    exact blk2_disj hxy hz.2.1 hz.1 hz'.2.1 hz'.1 hne
  · exact le_trans (by exact_mod_cast card_le_card (codIdx_subset x y T)) hT
  · have h1 : (codeg A x y T : ℝ) ≤ (blockCount (codIdx G x y T) (blk2 x y) A : ℝ) + 2 := by
      exact_mod_cast codeg_le_blockCount (mem_powerset.1 (hsub hA)) x y T
    have h2 := blockMean_blk2 (ρ := ρ) (G := G) hxy T
    have h3 := hbad A hA
    linarith only [h1, h2, h3]

theorem sum_bad_H_low
    (hbad : ∀ A ∈ Bad, (dg H y (nbIn A x T) : ℝ) < ρ * (dg H y (nbIn G x T) : ℝ) - t) :
    ∑ A ∈ Bad, wt ρ G A ≤ Real.exp (-(t ^ 2 / (4 * m))) := by
  refine tail_lower ρ hρ0 hρ1 (K := nbIn H y (nbIn G x T)) (B := blk1 x)
    (fun z hz => blk1_subset z (nbIn_subset _ _ _ hz)) (fun z _ z' _ hne => blk1_disj x z z' hne)
    hm0 ?_ ht hsub fun A hA => ?_
  · have hs : nbIn H y (nbIn G x T) ⊆ T := (nbIn_subset _ _ _).trans (nbIn_subset _ _ _)
    exact le_trans (by exact_mod_cast card_le_card hs) hT
  · rw [blockMean_blk1, blockCount_blk1_H (mem_powerset.1 (hsub hA))]
    exact (hbad A hA).le

theorem sum_bad_H_up
    (hbad : ∀ A ∈ Bad, ρ * (dg H y (nbIn G x T) : ℝ) + t < (dg H y (nbIn A x T) : ℝ)) :
    ∑ A ∈ Bad, wt ρ G A ≤ Real.exp (-(t ^ 2 / (4 * m))) := by
  refine tail_upper ρ hρ0 hρ1 (K := nbIn H y (nbIn G x T)) (B := blk1 x)
    (fun z hz => blk1_subset z (nbIn_subset _ _ _ hz)) (fun z _ z' _ hne => blk1_disj x z z' hne)
    hm0 ?_ ht hsub fun A hA => ?_
  · have hs : nbIn H y (nbIn G x T) ⊆ T := (nbIn_subset _ _ _).trans (nbIn_subset _ _ _)
    exact le_trans (by exact_mod_cast card_le_card hs) hT
  · rw [blockMean_blk1, blockCount_blk1_H (mem_powerset.1 (hsub hA))]
    exact (hbad A hA).le

end Events

/-! ### The union bound -/

theorem sum_union_le_real' {α : Type*} [DecidableEq α] (s t : Finset α) (f : α → ℝ)
    (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s ∪ t, f x ≤ ∑ x ∈ s, f x + ∑ x ∈ t, f x := by
  have h := sum_union_inter (s₁ := s) (s₂ := t) (f := f)
  have h2 : 0 ≤ ∑ x ∈ s ∩ t, f x := sum_nonneg fun x _ => hf x
  linarith only [h, h2]

theorem sum_biUnion_le_real' {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [biUnion_insert, sum_insert ha]
    exact (sum_union_le_real' _ _ f hf).trans (by linarith)

theorem exp_tail_mono {m t0 t : ℝ} (hm : 0 < m) (h0 : 0 < t0) (h : t0 ≤ t) :
    Real.exp (-(t ^ 2 / (4 * m))) ≤ Real.exp (-(t0 ^ 2 / (4 * m))) := by
  refine Real.exp_le_exp.2 (neg_le_neg ?_)
  gcongr

theorem poly_lt_exp5 {γ K n : ℝ} (hγ : 0 < γ) (hK : 1 ≤ K) (hn : 600 * 16 ^ 5 * K / γ ^ 10 < n) :
    5 * K * n ^ 4 * Real.exp (-(γ ^ 2 * n / 16)) < 1 := by
  have hn0 : 0 < n := lt_trans (by positivity) hn
  set u : ℝ := γ ^ 2 * n / 16 with hu
  have hu0 : 0 ≤ u := by positivity
  have hexp : u ^ 5 / 120 ≤ Real.exp u := by
    have := Real.pow_div_factorial_le_exp u hu0 5
    simpa [Nat.factorial] using this
  have hpow : u ^ 5 / 120 = γ ^ 10 * n ^ 5 / (16 ^ 5 * 120) := by rw [hu]; ring
  have h1 : 600 * 16 ^ 5 * K < γ ^ 10 * n := by
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith only [hn]
  have h2 : 5 * K * n ^ 4 < γ ^ 10 * n ^ 5 / (16 ^ 5 * 120) := by
    rw [lt_div_iff₀ (by positivity)]
    have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < n ^ 4)
    nlinarith only [this]
  rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos u)]
  linarith only [hexp, hpow, h2]

-- the union bound over five families of events is a long elaboration
set_option maxHeartbeats 1600000 in
/-- **Random sparse reserve graphs.** -/
theorem exists_reserve (S : Finset V) (G H : Finset (Sym2 V)) (𝒯 : Finset (Finset V))
    {ρ γ : ℝ} {K : ℕ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hT : ∀ T ∈ 𝒯, #T ≤ #S) (hTK : #𝒯 ≤ K * #S ^ 2)
    (hn : 600 * 16 ^ 5 * ((K : ℝ) + 1) / γ ^ 10 < #S) :
    ∃ R ⊆ G, ∀ x ∈ S, ∀ y ∈ S, ∀ T ∈ 𝒯,
      |(dg R x T : ℝ) - ρ * dg G x T| ≤ γ * #S ∧
      (x ≠ y → (codeg R x y T : ℝ) ≤ ρ ^ 2 * codeg G x y T + γ * #S) ∧
      |(dg H y (nbIn R x T) : ℝ) - ρ * dg H y (nbIn G x T)| ≤ γ * #S := by
  classical
  set n : ℕ := #S with hndef
  have hK1 : (1 : ℝ) ≤ (K : ℝ) + 1 := by have : (0 : ℝ) ≤ K := Nat.cast_nonneg K; linarith
  have hn0 : (0 : ℝ) < n := lt_trans (by positivity) hn
  -- `γ n ≥ 4`
  have hγn : 4 ≤ γ * (n : ℝ) := by
    have h1 : 600 * 16 ^ 5 / γ ^ 10 < (n : ℝ) := by
      refine lt_of_le_of_lt ?_ hn
      rw [div_le_div_iff_of_pos_right (by positivity)]
      nlinarith only [hK1]
    have h2 : 600 * 16 ^ 5 / γ ≤ 600 * 16 ^ 5 / γ ^ 10 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      calc γ ^ 10 ≤ γ ^ 1 := pow_le_pow_of_le_one hγ.le hγ1 (by norm_num)
        _ = γ := pow_one γ
    have h3 : 600 * 16 ^ 5 / γ < (n : ℝ) := lt_of_le_of_lt h2 h1
    rw [div_lt_iff₀ hγ] at h3
    nlinarith only [h3]
  set Q : ℝ := Real.exp (-(γ ^ 2 * (n : ℝ) / 16)) with hQdef
  have hQ0 : 0 < Q := Real.exp_pos _
  -- a deviation of at least `γn/2` costs at most `Q`
  have hQt : ∀ t : ℝ, γ * (n : ℝ) / 2 ≤ t → Real.exp (-(t ^ 2 / (4 * (n : ℝ)))) ≤ Q := by
    intro t ht
    have h := exp_tail_mono hn0 (t0 := γ * (n : ℝ) / 2) (by positivity) ht
    refine h.trans (le_of_eq ?_)
    rw [hQdef]
    congr 1
    field_simp
    ring
  have hTn : ∀ T ∈ 𝒯, (#T : ℝ) ≤ n := fun T hTm => by exact_mod_cast hT T hTm
  set Good : Finset (Sym2 V) → V → V → Finset V → Prop := fun A x y T =>
    |(dg A x T : ℝ) - ρ * dg G x T| ≤ γ * n ∧
      (x ≠ y → (codeg A x y T : ℝ) ≤ ρ ^ 2 * codeg G x y T + γ * n) ∧
      |(dg H y (nbIn A x T) : ℝ) - ρ * dg H y (nbIn G x T)| ≤ γ * n with hGood
  set bad : (V × V) × Finset V → Finset (Finset (Sym2 V)) := fun q =>
    G.powerset.filter fun A => ¬ Good A q.1.1 q.1.2 q.2 with hbad
  set Bad : Finset (Finset (Sym2 V)) := ((S ×ˢ S) ×ˢ 𝒯).biUnion bad with hBad
  have hnn : ∀ A : Finset (Sym2 V), 0 ≤ wt ρ G A := fun A => wt_nonneg hρ0 hρ1 G A
  -- each triple fails with weight at most `5Q`
  have hper : ∀ q ∈ (S ×ˢ S) ×ˢ 𝒯, ∑ A ∈ bad q, wt ρ G A ≤ 5 * Q := by
    rintro ⟨⟨x, y⟩, T⟩ hq
    have hTm : T ∈ 𝒯 := (mem_product.1 hq).2
    have hTc := hTn T hTm
    have htpos : 0 < γ * (n : ℝ) := by positivity
    let b1 := G.powerset.filter fun A => ρ * (dg G x T : ℝ) + γ * n < (dg A x T : ℝ)
    let b2 := G.powerset.filter fun A => (dg A x T : ℝ) < ρ * (dg G x T : ℝ) - γ * n
    let b3 := G.powerset.filter fun A =>
      x ≠ y ∧ ρ ^ 2 * (codeg G x y T : ℝ) + γ * n < (codeg A x y T : ℝ)
    let b4 := G.powerset.filter fun A =>
      (dg H y (nbIn A x T) : ℝ) < ρ * (dg H y (nbIn G x T) : ℝ) - γ * n
    let b5 := G.powerset.filter fun A =>
      ρ * (dg H y (nbIn G x T) : ℝ) + γ * n < (dg H y (nbIn A x T) : ℝ)
    have hsplit : bad ((x, y), T) ⊆ b1 ∪ b2 ∪ b3 ∪ b4 ∪ b5 := by
      intro A hA
      simp only [hbad, hGood, mem_filter, abs_le, not_and_or, not_le] at hA
      obtain ⟨hAm, hA⟩ := hA
      simp only [b1, b2, b3, b4, b5, mem_union, mem_filter]
      rcases hA with (h | h) | h | (h | h)
      · left; left; left; right; exact ⟨hAm, by linarith⟩
      · left; left; left; left; exact ⟨hAm, by linarith⟩
      · push_neg at h
        left; left; right; exact ⟨hAm, h.1, h.2⟩
      · left; right; exact ⟨hAm, by linarith⟩
      · right; exact ⟨hAm, by linarith⟩
    have e1 : ∑ A ∈ b1, wt ρ G A ≤ Q :=
      (sum_bad_dg_up hρ0 hρ1 G x T hn0 hTc htpos (filter_subset _ _)
        fun A hA => (mem_filter.1 hA).2).trans (hQt _ (by linarith))
    have e2 : ∑ A ∈ b2, wt ρ G A ≤ Q :=
      (sum_bad_dg_low hρ0 hρ1 G x T hn0 hTc htpos (filter_subset _ _)
        fun A hA => (mem_filter.1 hA).2).trans (hQt _ (by linarith))
    have e3 : ∑ A ∈ b3, wt ρ G A ≤ Q := by
      rcases eq_or_ne x y with rfl | hxy
      · have : b3 = ∅ := filter_eq_empty_iff.2 fun A _ h => h.1 rfl
        rw [this, sum_empty]
        exact hQ0.le
      · refine (sum_bad_codeg hρ0 hρ1 G x y T hn0 hTc (t := γ * n - 2) (by linarith)
          (filter_subset _ _) (hxy := hxy) fun A hA => ?_).trans (hQt _ (by linarith))
        have := (mem_filter.1 hA).2.2
        linarith
    have e4 : ∑ A ∈ b4, wt ρ G A ≤ Q :=
      (sum_bad_H_low hρ0 hρ1 G H x y T hn0 hTc htpos (filter_subset _ _)
        fun A hA => (mem_filter.1 hA).2).trans (hQt _ (by linarith))
    have e5 : ∑ A ∈ b5, wt ρ G A ≤ Q :=
      (sum_bad_H_up hρ0 hρ1 G H x y T hn0 hTc htpos (filter_subset _ _)
        fun A hA => (mem_filter.1 hA).2).trans (hQt _ (by linarith))
    calc ∑ A ∈ bad ((x, y), T), wt ρ G A ≤ ∑ A ∈ b1 ∪ b2 ∪ b3 ∪ b4 ∪ b5, wt ρ G A :=
          sum_le_sum_of_subset_of_nonneg hsplit fun A _ _ => hnn A
      _ ≤ ∑ A ∈ b1, wt ρ G A + ∑ A ∈ b2, wt ρ G A + ∑ A ∈ b3, wt ρ G A + ∑ A ∈ b4, wt ρ G A +
          ∑ A ∈ b5, wt ρ G A := by
        have u := fun (s t : Finset (Finset (Sym2 V))) =>
          sum_union_le_real' s t (wt ρ G) hnn
        linarith [u (b1 ∪ b2 ∪ b3 ∪ b4) b5, u (b1 ∪ b2 ∪ b3) b4, u (b1 ∪ b2) b3, u b1 b2]
      _ ≤ 5 * Q := by linarith
  -- the union bound
  have htotal : ∑ A ∈ Bad, wt ρ G A < 1 := by
    have h1 : ∑ A ∈ Bad, wt ρ G A ≤ ∑ q ∈ (S ×ˢ S) ×ˢ 𝒯, ∑ A ∈ bad q, wt ρ G A :=
      sum_biUnion_le_real' _ _ _ hnn
    have h2 : ∑ q ∈ (S ×ˢ S) ×ˢ 𝒯, ∑ A ∈ bad q, wt ρ G A ≤ ∑ _q ∈ (S ×ˢ S) ×ˢ 𝒯, 5 * Q :=
      sum_le_sum hper
    have h3 : ∑ _q ∈ (S ×ˢ S) ×ˢ 𝒯, (5 * Q) = ((n * n * #𝒯 : ℕ) : ℝ) * (5 * Q) := by
      rw [sum_const, nsmul_eq_mul, card_product, card_product]
    have h4 : ((n * n * #𝒯 : ℕ) : ℝ) ≤ ((K : ℝ) + 1) * (n : ℝ) ^ 4 := by
      have : (#𝒯 : ℝ) ≤ (K : ℝ) * (n : ℝ) ^ 2 := by exact_mod_cast hTK
      push_cast
      nlinarith [sq_nonneg (n : ℝ), pow_pos hn0 4]
    have h5 := poly_lt_exp5 hγ hK1 hn
    have h6 : ((n * n * #𝒯 : ℕ) : ℝ) * (5 * Q) ≤ 5 * ((K : ℝ) + 1) * (n : ℝ) ^ 4 * Q := by
      nlinarith [hQ0]
    linarith
  obtain ⟨R, hRG, hRbad⟩ := exists_of_sum_lt_one (ρ := ρ) G (biUnion_subset.2 fun q _ =>
    filter_subset _ _) htotal
  refine ⟨R, hRG, fun x hx y hy T hTm => ?_⟩
  by_contra hcon
  exact hRbad (mem_biUnion.2 ⟨((x, y), T), mem_product.2 ⟨mem_product.2 ⟨hx, hy⟩, hTm⟩,
    mem_filter.2 ⟨mem_powerset.2 hRG, hcon⟩⟩)

end BKLOT
