/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Prop89

/-!
# The reserve of Lemma 8.1 of BKLOT, for triangles

A `ρ`-random subgraph `R` of a tripartite edge set `G` with classes of size `n` satisfies, with
positive probability:
* every vertex has `ρ d_G(v, V_j) ± βn` neighbours in every class `V_j`;
* between any two sets `S ⊆ V_i`, `T ⊆ V_j` with at least `κ n²` edges of `G`, `R` keeps at least
  half of the expected number `ρ e_G(S, T)`.
The second property replaces the regularity lemma of the paper: it is what makes the neighbourhood
of every vertex carry a near-perfect matching of `R` (by Hall's theorem with deficiency), robustly.
The union bound is over `18 n` degree events and `9 · 4ⁿ` pairs of sets; the size condition is
left as a hypothesis.
-/

@[expose] public section

open Finset BKLO.Bern

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The edges of `X` between `S` and `T`. -/
def eST (X : Finset (Sym2 W)) (S T : Finset W) : Finset (Sym2 W) :=
  X.filter fun e => ∃ x ∈ S, ∃ y ∈ T, e = s(x, y)

theorem eST_mono {X Y : Finset (Sym2 W)} (h : X ⊆ Y) (S T : Finset W) : eST X S T ⊆ eST Y S T :=
  fun e he => mem_filter.2 ⟨h (mem_filter.1 he).1, (mem_filter.1 he).2⟩

/-- The singleton blocks. -/
def blk0 (e : Sym2 W) : Finset (Sym2 W) := {e}

theorem blockCount_blk0 {A K : Finset (Sym2 W)} : blockCount K blk0 A = #(K ∩ A) := by
  unfold blockCount blk0
  congr 1
  ext e
  simp [singleton_subset_iff]

theorem blockMean_blk0 (ρ : ℝ) (K : Finset (Sym2 W)) : blockMean ρ K blk0 = ρ * (#K : ℝ) := by
  unfold blockMean blk0
  simp [mul_comm]

/-- **The reserve of Lemma 8.1.** -/
theorem exists_reserve81 (part : W → Fin 3) (G : Finset (Sym2 W)) {n : ℕ} {ρ β κ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hβ : 0 < β) (hκ : 0 < κ) (hρpos : 0 < ρ)
    (hn : ∀ j, #(cl part j) = n) (hn0 : 0 < n)
    (hbig : 18 * (Fintype.card W : ℝ) * Real.exp (-(β ^ 2 * n / 4)) +
      9 * 4 ^ n * Real.exp (-(ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16)) < 1) :
    ∃ R ⊆ G, (∀ v (j : Fin 3), |(dcl part R v j : ℝ) - ρ * dcl part G v j| ≤ β * n) ∧
      ∀ (i j : Fin 3) (S T : Finset W), S ⊆ cl part i → T ⊆ cl part j →
        κ * (n : ℝ) ^ 2 ≤ #(eST G S T) → ρ * #(eST G S T) / 2 ≤ #(eST R S T) := by
  classical
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn0
  set Q1 := Real.exp (-(β ^ 2 * n / 4)) with hQ1
  set Q2 := Real.exp (-(ρ ^ 2 * κ * (n : ℝ) ^ 2 / 16)) with hQ2
  have hnn : ∀ A : Finset (Sym2 W), 0 ≤ wt ρ G A := fun A => wt_nonneg hρ0 hρ1 G A
  -- the degree events
  set Ev1 : W × Fin 3 → Finset (Finset (Sym2 W)) := fun q => G.powerset.filter fun A =>
    ¬ |(dcl part A q.1 q.2 : ℝ) - ρ * dcl part G q.1 q.2| ≤ β * n with hEv1
  have hper1 : ∀ q, ∑ A ∈ Ev1 q, wt ρ G A ≤ 2 * Q1 := by
    rintro ⟨v, j⟩
    have hTc : (#(cl part j) : ℝ) ≤ n := by rw [hn]
    have htpos : 0 < β * (n : ℝ) := by positivity
    have hQt : Real.exp (-((β * n) ^ 2 / (4 * n))) = Q1 := by
      rw [hQ1]; congr 1; field_simp
    let b1 := G.powerset.filter fun A => ρ * (dg G v (cl part j) : ℝ) + β * n <
      (dg A v (cl part j) : ℝ)
    let b2 := G.powerset.filter fun A => (dg A v (cl part j) : ℝ) <
      ρ * (dg G v (cl part j) : ℝ) - β * n
    have hsplit : Ev1 (v, j) ⊆ b1 ∪ b2 := by
      intro A hA
      simp only [hEv1, mem_filter, abs_le, not_and_or, not_le] at hA
      obtain ⟨hAm, hA⟩ := hA
      simp only [b1, b2, mem_union, mem_filter]
      change (dg A v (cl part j) : ℝ) - ρ * dg G v (cl part j) < -(β * n) ∨
        β * n < (dg A v (cl part j) : ℝ) - ρ * dg G v (cl part j) at hA
      rcases hA with h | h
      · exact Or.inr ⟨hAm, by linarith⟩
      · exact Or.inl ⟨hAm, by linarith⟩
    have e1 : ∑ A ∈ b1, wt ρ G A ≤ Q1 := by
      have := sum_bad_dg_up hρ0 hρ1 G v (cl part j) hnR hTc htpos (filter_subset _ _)
        fun A hA => (mem_filter.1 hA).2
      rwa [hQt] at this
    have e2 : ∑ A ∈ b2, wt ρ G A ≤ Q1 := by
      have := sum_bad_dg_low hρ0 hρ1 G v (cl part j) hnR hTc htpos (filter_subset _ _)
        fun A hA => (mem_filter.1 hA).2
      rwa [hQt] at this
    calc ∑ A ∈ Ev1 (v, j), wt ρ G A ≤ ∑ A ∈ b1 ∪ b2, wt ρ G A :=
          sum_le_sum_of_subset_of_nonneg hsplit fun A _ _ => hnn A
      _ ≤ ∑ A ∈ b1, wt ρ G A + ∑ A ∈ b2, wt ρ G A := sum_union_le_real' _ _ _ hnn
      _ ≤ 2 * Q1 := by linarith
  -- the pair events
  set Pairs : Finset (Fin 3 × Fin 3 × Finset W × Finset W) :=
    univ.biUnion fun ij : Fin 3 × Fin 3 => ((cl part ij.1).powerset ×ˢ (cl part ij.2).powerset).image
      fun ST => (ij.1, ij.2, ST.1, ST.2) with hPairs
  have hcardP : (#Pairs : ℝ) ≤ 9 * 4 ^ n := by
    have : #Pairs ≤ 9 * 4 ^ n := by
      refine card_biUnion_le.trans ?_
      calc ∑ ij : Fin 3 × Fin 3, #(((cl part ij.1).powerset ×ˢ (cl part ij.2).powerset).image
            fun ST => (ij.1, ij.2, ST.1, ST.2))
          ≤ ∑ _ij : Fin 3 × Fin 3, 4 ^ n := sum_le_sum fun ij _ => card_image_le.trans (by
            rw [card_product, card_powerset, card_powerset, hn, hn, ← mul_pow]; norm_num)
        _ = 9 * 4 ^ n := by simp
    exact_mod_cast this
  set Ev2 : Fin 3 × Fin 3 × Finset W × Finset W → Finset (Finset (Sym2 W)) := fun q =>
    G.powerset.filter fun A => κ * (n : ℝ) ^ 2 ≤ #(eST G q.2.2.1 q.2.2.2) ∧
      (#(eST G q.2.2.1 q.2.2.2 ∩ A) : ℝ) < ρ * #(eST G q.2.2.1 q.2.2.2) / 2 with hEv2
  have hper2 : ∀ q, ∑ A ∈ Ev2 q, wt ρ G A ≤ Q2 := by
    rintro ⟨i, j, S, T⟩
    set K := eST G S T
    by_cases hK : κ * (n : ℝ) ^ 2 ≤ #K
    · have hKpos : (0 : ℝ) < #K := lt_of_lt_of_le (by positivity) hK
      have := tail_lower ρ hρ0 hρ1 (I := G) (K := K) (B := blk0) (fun e he => by
          simp only [blk0, singleton_subset_iff]; exact (mem_filter.1 he).1)
        (fun z _ z' _ hne => by simp [blk0, hne]) hKpos le_rfl
        (t := ρ * #K / 2) (by positivity) (Bad := Ev2 (i, j, S, T)) (filter_subset _ _)
        (fun A hA => by
          rw [blockCount_blk0, blockMean_blk0]
          have h2 : (#(K ∩ A) : ℝ) < ρ * #K / 2 := (mem_filter.1 hA).2.2
          linarith)
      refine this.trans (le_of_le_of_eq (Real.exp_le_exp.2 ?_) hQ2.symm)
      have h1 : (ρ * #K / 2) ^ 2 / (4 * #K) = ρ ^ 2 * #K / 16 := by field_simp; ring
      rw [h1, neg_le_neg_iff]
      have : ρ ^ 2 * κ * (n : ℝ) ^ 2 ≤ ρ ^ 2 * #K := by
        have := mul_le_mul_of_nonneg_left hK (sq_nonneg ρ)
        linarith
      linarith
    · have : Ev2 (i, j, S, T) = ∅ := filter_eq_empty_iff.2 fun A _ h => hK h.1
      rw [this, sum_empty]
      exact (Real.exp_pos _).le
  -- the union bound
  set Bad := (univ : Finset (W × Fin 3)).biUnion Ev1 ∪ Pairs.biUnion Ev2 with hBad
  have htotal : ∑ A ∈ Bad, wt ρ G A < 1 := by
    have h1 := sum_union_le_real' ((univ : Finset (W × Fin 3)).biUnion Ev1) (Pairs.biUnion Ev2)
      (wt ρ G) hnn
    have h2 : ∑ A ∈ (univ : Finset (W × Fin 3)).biUnion Ev1, wt ρ G A ≤
        18 * (Fintype.card W : ℝ) * Q1 := by
      refine (sum_biUnion_le_real' _ _ _ hnn).trans ?_
      refine (sum_le_sum fun q _ => hper1 q).trans ?_
      rw [sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_fin]
      push_cast
      have : 0 ≤ Q1 := (Real.exp_pos _).le
      nlinarith
    have h3 : ∑ A ∈ Pairs.biUnion Ev2, wt ρ G A ≤ 9 * 4 ^ n * Q2 := by
      refine (sum_biUnion_le_real' _ _ _ hnn).trans ?_
      refine (sum_le_sum fun q _ => hper2 q).trans ?_
      rw [sum_const, nsmul_eq_mul]
      have : 0 ≤ Q2 := (Real.exp_pos _).le
      nlinarith
    linarith
  obtain ⟨R, hRG, hRbad⟩ := exists_of_sum_lt_one (ρ := ρ) G (union_subset
    (biUnion_subset.2 fun q _ => filter_subset _ _) (biUnion_subset.2 fun q _ => filter_subset _ _))
    htotal
  refine ⟨R, hRG, fun v j => ?_, fun i j S T hS hT hK => ?_⟩
  · by_contra hcon
    exact hRbad (mem_union_left _ (mem_biUnion.2 ⟨(v, j), mem_univ _,
      mem_filter.2 ⟨mem_powerset.2 hRG, hcon⟩⟩))
  · by_contra hcon
    push Not at hcon
    have hRK : eST R S T = eST G S T ∩ R := by
      ext e; simp only [eST, mem_filter, mem_inter]
      constructor
      · rintro ⟨he, h⟩; exact ⟨⟨hRG he, h⟩, he⟩
      · rintro ⟨⟨-, h⟩, he⟩; exact ⟨he, h⟩
    rw [hRK] at hcon
    refine hRbad (mem_union_right _ (mem_biUnion.2 ⟨(i, j, S, T), ?_,
      mem_filter.2 ⟨mem_powerset.2 hRG, hK, hcon⟩⟩))
    exact mem_biUnion.2 ⟨(i, j), mem_univ _, mem_image.2 ⟨(S, T), mem_product.2
      ⟨mem_powerset.2 hS, mem_powerset.2 hT⟩, rfl⟩⟩

end BKLOT
