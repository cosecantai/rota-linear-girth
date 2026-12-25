/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Prop810
public import BKLOT.Rook

/-!
# Making a tripartite graph `K₃`-divisible (Proposition 8.9 of BKLOT, for triangles)

Let `G` be a tripartite edge set with classes of size `n`, in which every vertex has at least `D`
neighbours in each other class, and the degrees of every vertex into the two other classes differ
by at most `a`. Let `m_v` be the smaller of the two degrees of `v`, `a_{v,j} = d(v, V_j) - m_v`,
`N_j = ∑_{v ∈ V_j} m_v` and `N = min N_j`; spread `M_j = N_j - N` (at most `a n`) evenly as
`p_v` over `V_j`. Removing, between every two classes, a subgraph with degrees
`c + a_{v,j} + p_v` (Proposition 8.10) leaves every vertex with `m_v - p_v - c` neighbours in each
other class.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The classes of a tripartite vertex set. -/
def cl (part : W → Fin 3) (j : Fin 3) : Finset W := univ.filter fun w => part w = j

/-- The degree of `v` into the class `j`. -/
def dcl (part : W → Fin 3) (G : Finset (Sym2 W)) (v : W) (j : Fin 3) : ℕ :=
  #((cl part j).filter fun w => s(v, w) ∈ G)

/-- Spreading `M` as evenly as possible over a set `C` of size `n`. -/
noncomputable def spread (C : Finset W) (M : ℕ) (v : W) : ℕ :=
  M / #C + if rIdx C v < M % #C then 1 else 0

theorem sum_spread (C : Finset W) (M : ℕ) (hC : 0 < #C) : ∑ v ∈ C, spread C M v = M := by
  classical
  unfold spread
  rw [sum_add_distrib, sum_const, smul_eq_mul, sum_boole]
  have : #(C.filter fun v => rIdx C v < M % #C) = M % #C := by
    rw [card_filter_rIdx C (fun i => i < M % #C)]
    have hlt : M % #C ≤ #C := (Nat.mod_lt _ hC).le
    rw [show (range #C).filter (fun i => i < M % #C) = range (M % #C) by
      ext i; simp only [mem_filter, mem_range]; omega, card_range]
  rw [this]
  simp only [Nat.cast_id]
  exact Nat.div_add_mod M #C

theorem spread_le (C : Finset W) (M : ℕ) (v : W) : spread C M v ≤ M / #C + 1 := by
  unfold spread; split_ifs <;> omega

theorem sum_dcl_comm (part : W → Fin 3) (G : Finset (Sym2 W)) (j j' : Fin 3) :
    ∑ v ∈ cl part j, dcl part G v j' = ∑ w ∈ cl part j', dcl part G w j := by
  classical
  unfold dcl
  simp only [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun v _ => ?_
  rw [Sym2.eq_swap]

/-- **Proposition 8.9 for triangles.** -/
theorem exists_divisible_removal (part : W → Fin 3) (G : Finset (Sym2 W)) {n D a c : ℕ}
    (hn : ∀ j, #(cl part j) = n) (hpos : 0 < n)
    (hG3 : ∀ x y, s(x, y) ∈ G → part x ≠ part y)
    (hD : ∀ v j, j ≠ part v → D ≤ dcl part G v j)
    (hbal : ∀ v j j', j ≠ part v → j' ≠ part v → dcl part G v j ≤ dcl part G v j' + a)
    (hroom : (n - D) * (c + a + (a + 1)) + 2 * (c + a + (a + 1)) ^ 2 +
      2 * (c + a + (a + 1)) < D * c) :
    ∃ H ⊆ G, (∀ v j j', j ≠ part v → j' ≠ part v →
        dcl part (G \ H) v j = dcl part (G \ H) v j') ∧
      ∀ v j, dcl part H v j ≤ c + a + (a + 1) := by
  classical
  -- the data of the proof
  set mm : W → ℕ := fun v => min (dcl part G v (part v + 1)) (dcl part G v (part v + 2)) with hmm
  set Nj : Fin 3 → ℕ := fun j => ∑ v ∈ cl part j, mm v with hNj
  set N := min (Nj 0) (min (Nj 1) (Nj 2)) with hN
  set p : W → ℕ := fun v => spread (cl part (part v)) (Nj (part v) - N) v with hp
  set nv : W → Fin 3 → ℕ := fun v j => c + (dcl part G v j - mm v) + p v with hnv
  have hother : ∀ v (j : Fin 3), j ≠ part v → j = part v + 1 ∨ j = part v + 2 := by
    intro v j hj
    generalize part v = t at hj ⊢
    revert t j; decide
  have hmmle : ∀ v j, j ≠ part v → mm v ≤ dcl part G v j := by
    intro v j hj
    rcases hother v j hj with rfl | rfl
    · exact min_le_left _ _
    · exact min_le_right _ _
  have hdiff : ∀ v j, j ≠ part v → dcl part G v j - mm v ≤ a := by
    intro v j hj
    have h1 := hbal v j (part v + 1) hj (by generalize part v = t; revert t; decide)
    have h2 := hbal v j (part v + 2) hj (by generalize part v = t; revert t; decide)
    simp only [hmm]
    omega
  -- `N_j - N ≤ a n`
  have hNjle : ∀ j j', j ≠ j' → Nj j ≤ Nj j' + a * n := by
    intro j j' hjj'
    have hs := sum_dcl_comm part G j j'
    have h1 : Nj j + ∑ v ∈ cl part j, (dcl part G v j' - mm v) = ∑ v ∈ cl part j, dcl part G v j' := by
      rw [hNj]; simp only
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have := hmmle v j' (by rw [(mem_filter.1 hv).2]; exact Ne.symm hjj')
      omega
    have h2 : ∑ w ∈ cl part j', dcl part G w j ≤ Nj j' + a * n := by
      rw [hNj]; simp only
      calc ∑ w ∈ cl part j', dcl part G w j ≤ ∑ w ∈ cl part j', (mm w + a) :=
            sum_le_sum fun w hw => by
              have := hdiff w j (by rw [(mem_filter.1 hw).2]; exact hjj')
              have := hmmle w j (by rw [(mem_filter.1 hw).2]; exact hjj')
              omega
        _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul, hn j', Nat.mul_comm]
    omega
  have hM : ∀ j, Nj j - N ≤ a * n := by
    intro j
    have h01 := hNjle j 0; have h02 := hNjle j 1; have h03 := hNjle j 2
    simp only [hN]
    fin_cases j <;> simp at h01 h02 h03 ⊢ <;> omega
  have hp_le : ∀ v, p v ≤ a + 1 := by
    intro v
    refine (spread_le _ _ v).trans ?_
    rw [hn]
    have := Nat.div_le_div_right (c := n) (hM (part v))
    rw [Nat.mul_div_cancel _ hpos] at this
    omega
  have hsum_p : ∀ j, ∑ v ∈ cl part j, p v = Nj j - N := by
    intro j
    rw [← sum_spread (cl part j) (Nj j - N) (by rw [hn]; exact hpos)]
    refine sum_congr rfl fun v hv => ?_
    simp only [hp, (mem_filter.1 hv).2]
  have hhi : ∀ v j, j ≠ part v → nv v j ≤ c + a + (a + 1) := by
    intro v j hj
    have := hdiff v j hj
    have := hp_le v
    simp only [hnv]
    omega
  -- the sums of the prescribed degrees between two classes
  have hsumnv : ∀ j₁ j₂, j₁ ≠ j₂ →
      ∑ v ∈ cl part j₁, nv v j₂ + N = n * c + ∑ v ∈ cl part j₁, dcl part G v j₂ := by
    intro j₁ j₂ hj
    have hmmd : ∑ v ∈ cl part j₁, mm v + ∑ v ∈ cl part j₁, (dcl part G v j₂ - mm v) =
        ∑ v ∈ cl part j₁, dcl part G v j₂ := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun v hv => ?_
      have := hmmle v j₂ (by rw [(mem_filter.1 hv).2]; exact Ne.symm hj)
      omega
    have hNle : N ≤ Nj j₁ := by
      simp only [hN]; fin_cases j₁ <;> simp
    have e1 : ∑ v ∈ cl part j₁, nv v j₂ =
        n * c + ∑ v ∈ cl part j₁, (dcl part G v j₂ - mm v) + (Nj j₁ - N) := by
      simp only [hnv]
      rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hn, hsum_p j₁]
    have e2 : Nj j₁ = ∑ v ∈ cl part j₁, mm v := rfl
    omega
  -- the subgraph between two classes
  have hpair : ∀ j₁ j₂ : Fin 3, ∃ E : Finset (W × W), j₁ ≠ j₂ →
      E ⊆ cl part j₁ ×ˢ cl part j₂ ∧ (∀ q ∈ E, s(q.1, q.2) ∈ G) ∧
      (∀ v ∈ cl part j₁, #(E.filter fun q => q.1 = v) = nv v j₂) ∧
      (∀ w ∈ cl part j₂, #(E.filter fun q => q.2 = w) = nv w j₁) := by
    intro j₁ j₂
    by_cases hj : j₁ = j₂
    · exact ⟨∅, fun h => absurd hj h⟩
    set nn : W → ℕ := fun v => if part v = j₁ then nv v j₂ else nv v j₁ with hnn
    have hpj : ∀ v ∈ cl part j₁, part v = j₁ := fun v hv => (mem_filter.1 hv).2
    have hpj' : ∀ v ∈ cl part j₂, part v = j₂ := fun v hv => (mem_filter.1 hv).2
    obtain ⟨E, hEsub, hEG, hE1, hE2⟩ := exists_degree_subgraph (A := cl part j₁) (B := cl part j₂)
      (r := fun x y => s(x, y) ∈ G) (n := nn) (N := n) (D := D) (lo := c)
      (hi := c + a + (a + 1)) (hn j₁) (hn j₂)
      (fun x hx => hD x j₂ (by rw [hpj x hx]; exact Ne.symm hj))
      (fun y hy => by
        have := hD y j₁ (by rw [hpj' y hy]; exact hj)
        unfold dcl at this
        rwa [show ((cl part j₁).filter fun x => s(x, y) ∈ G) =
          (cl part j₁).filter fun w => s(y, w) ∈ G from filter_congr fun x _ => by
            rw [Sym2.eq_swap]])
      (fun v hv => by
        rcases mem_union.1 hv with hv | hv
        · simp only [hnn, if_pos (hpj v hv), hnv]; omega
        · simp only [hnn, if_neg (show ¬ part v = j₁ from
            fun h => hj ((hpj' v hv).symm.trans h).symm), hnv]; omega)
      (fun v hv => by
        rcases mem_union.1 hv with hv | hv
        · simp only [hnn, if_pos (hpj v hv)]
          exact hhi v j₂ (by rw [hpj v hv]; exact Ne.symm hj)
        · simp only [hnn, if_neg (show ¬ part v = j₁ from
            fun h => hj ((hpj' v hv).symm.trans h).symm)]
          exact hhi v j₁ (by rw [hpj' v hv]; exact hj))
      (by
        rw [sum_congr rfl fun v hv => (show nn v = nv v j₂ by simp [hnn, hpj v hv]),
          sum_congr rfl fun w hw => (show nn w = nv w j₁ by
            simp [hnn, hpj' w hw, Ne.symm hj])]
        have h1 := hsumnv j₁ j₂ hj
        have h2 := hsumnv j₂ j₁ (Ne.symm hj)
        rw [sum_dcl_comm part G j₁ j₂] at h1
        omega) hroom
    refine ⟨E, fun _ => ⟨hEsub, hEG, fun v hv => ?_, fun w hw => ?_⟩⟩
    · rw [hE1 v hv]; simp [hnn, hpj v hv]
    · rw [hE2 w hw]; simp [hnn, hpj' w hw, Ne.symm hj]
  choose E hE using hpair
  set JJ := (univ : Finset (Fin 3 × Fin 3)).filter fun jj => jj.1 < jj.2 with hJJ
  set H := JJ.biUnion fun jj => (E jj.1 jj.2).image fun q => s(q.1, q.2) with hH
  have hmemH : ∀ x y, s(x, y) ∈ H ↔
      (part x < part y ∧ (x, y) ∈ E (part x) (part y)) ∨
        (part y < part x ∧ (y, x) ∈ E (part y) (part x)) := by
    intro x y
    constructor
    · intro h
      obtain ⟨jj, hjj, h⟩ := mem_biUnion.1 h
      obtain ⟨q, hq, hqe⟩ := mem_image.1 h
      have hlt := (mem_filter.1 hjj).2
      obtain ⟨hsub, -, -, -⟩ := hE jj.1 jj.2 (ne_of_lt hlt)
      obtain ⟨h1, h2⟩ := mem_product.1 (hsub hq)
      have hp1 := (mem_filter.1 h1).2
      have hp2 := (mem_filter.1 h2).2
      rcases Sym2.eq_iff.1 hqe with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · left; rw [hp1, hp2]; exact ⟨hlt, hq⟩
      · right; rw [hp1, hp2]; exact ⟨hlt, hq⟩
    · rintro (⟨hlt, h⟩ | ⟨hlt, h⟩)
      · exact mem_biUnion.2 ⟨(part x, part y), mem_filter.2 ⟨mem_univ _, hlt⟩,
          mem_image.2 ⟨(x, y), h, rfl⟩⟩
      · exact mem_biUnion.2 ⟨(part y, part x), mem_filter.2 ⟨mem_univ _, hlt⟩,
          mem_image.2 ⟨(y, x), h, Sym2.eq_swap⟩⟩
  have hHG : H ⊆ G := by
    intro e he
    obtain ⟨jj, hjj, he⟩ := mem_biUnion.1 he
    obtain ⟨q, hq, rfl⟩ := mem_image.1 he
    exact (hE jj.1 jj.2 (ne_of_lt (mem_filter.1 hjj).2)).2.1 q hq
  have hdclH : ∀ v j, j ≠ part v → dcl part H v j = nv v j := by
    intro v j hj
    have hvc : v ∈ cl part (part v) := mem_filter.2 ⟨mem_univ _, rfl⟩
    rcases lt_or_gt_of_ne hj with hlt | hlt
    · obtain ⟨hsub, -, -, hcol⟩ := hE j (part v) hj
      rw [← hcol v hvc]
      unfold dcl
      refine card_bij (fun w _ => (w, v)) (fun w hw => ?_) (fun w _ w' _ h => ?_) (fun q hq => ?_)
      · obtain ⟨hwc, hwH⟩ := mem_filter.1 hw
        have hwj := (mem_filter.1 hwc).2
        rcases (hmemH v w).1 hwH with ⟨hlt', -⟩ | ⟨-, h⟩
        · rw [hwj] at hlt'; exact absurd hlt (not_lt.2 hlt'.le)
        · rw [hwj] at h; exact mem_filter.2 ⟨h, rfl⟩
      · exact (Prod.mk.inj h).1
      · obtain ⟨hq, hq2⟩ := mem_filter.1 hq
        obtain ⟨h1, -⟩ := mem_product.1 (hsub hq)
        refine ⟨q.1, mem_filter.2 ⟨h1, (hmemH v q.1).2 (Or.inr ⟨?_, ?_⟩)⟩, ?_⟩
        · rw [(mem_filter.1 h1).2]; exact hlt
        · rw [(mem_filter.1 h1).2]
          have hqeq : (q.1, v) = q := Prod.ext rfl hq2.symm
          rw [hqeq]; exact hq
        · exact Prod.ext rfl hq2.symm
    · obtain ⟨hsub, -, hrow, -⟩ := hE (part v) j (Ne.symm hj)
      rw [← hrow v hvc]
      unfold dcl
      refine card_bij (fun w _ => (v, w)) (fun w hw => ?_) (fun w _ w' _ h => ?_) (fun q hq => ?_)
      · obtain ⟨hwc, hwH⟩ := mem_filter.1 hw
        have hwj := (mem_filter.1 hwc).2
        rcases (hmemH v w).1 hwH with ⟨-, h⟩ | ⟨hlt', -⟩
        · rw [hwj] at h; exact mem_filter.2 ⟨h, rfl⟩
        · rw [hwj] at hlt'; exact absurd hlt (not_lt.2 hlt'.le)
      · exact (Prod.mk.inj h).2
      · obtain ⟨hq, hq1⟩ := mem_filter.1 hq
        obtain ⟨-, h2⟩ := mem_product.1 (hsub hq)
        refine ⟨q.2, mem_filter.2 ⟨h2, (hmemH v q.2).2 (Or.inl ⟨?_, ?_⟩)⟩, ?_⟩
        · rw [(mem_filter.1 h2).2]; exact hlt
        · rw [(mem_filter.1 h2).2]
          have hqeq : (v, q.2) = q := Prod.ext hq1.symm rfl
          rw [hqeq]; exact hq
        · exact Prod.ext hq1.symm rfl
  have hdcl_sdiff : ∀ v j, dcl part (G \ H) v j = dcl part G v j - dcl part H v j := by
    intro v j
    unfold dcl
    rw [← card_sdiff_of_subset (by
      intro w hw
      obtain ⟨hwc, hwH⟩ := mem_filter.1 hw
      exact mem_filter.2 ⟨hwc, hHG hwH⟩)]
    congr 1
    ext w
    simp only [mem_filter, mem_sdiff]
    tauto
  refine ⟨H, hHG, fun v j j' hj hj' => ?_, fun v j => ?_⟩
  · rw [hdcl_sdiff, hdcl_sdiff, hdclH v j hj, hdclH v j' hj']
    have h1 := hmmle v j hj
    have h2 := hmmle v j' hj'
    simp only [hnv]
    omega
  · by_cases hj : j = part v
    · subst hj
      have : dcl part H v (part v) = 0 := by
        refine card_eq_zero.2 (filter_eq_empty_iff.2 fun w hw hwH => ?_)
        exact hG3 v w (hHG hwH) ((mem_filter.1 hw).2).symm
      rw [this]; exact Nat.zero_le _
    · rw [hdclH v j hj]; exact hhi v j hj

end BKLOT
