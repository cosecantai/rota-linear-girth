/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Sweep
public import BKLOT.StarMatching

/-!
# Lemma 9.1 and Corollary 9.3 of BKLOT, for triangles

**Lemma 9.1.** Let every apex `x ∈ U` have its neighbourhood `N_x = N_H(x, W)` split into two
disjoint halves of the same size in which every vertex sees more than half of the other half plus
`s₁ + s₂` vertices, let the codegrees of apices be at most `q (s₂ + 1)`, and let the initial
potential be below `2^{s₁+1}` (`BKLOT.pot_empty_le` bounds it by `|U| |W| (1+q)^D` when every vertex
of `W` is adjacent to at most `D` apices). Then the neighbourhoods have pairwise edge-disjoint
perfect matchings in `H`. The proof is the potential sweep of `BKLOT.sweep_process`, the spread
matchings being supplied by Hall's theorem (`BKLOT.exists_bip_spread`).

**Corollary 9.3.** With these matchings, the stars from the apices to their neighbourhoods
together with the matchings decompose into the triangles `{x, a, f_x a}`, and every vertex of `W`
meets at most as many matching edges as it has apex neighbours.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {V : Type*} [DecidableEq V]

/-- **Hall's theorem supplies the spread matchings.** -/
theorem spreadProvider_of_bip {H : Finset (Sym2 V)} {W : Finset V} {s₁ s₂ : ℕ} {x : V}
    {N₁ N₂ : Finset V} (hdisj : Disjoint N₁ N₂) (hN : N₁ ∪ N₂ = nbIn H x W) (hcard : #N₁ = #N₂)
    (h1 : ∀ v ∈ N₁, #N₂ + 2 * (s₁ + s₂) < 2 * dg H v N₂)
    (h2 : ∀ v ∈ N₂, #N₁ + 2 * (s₁ + s₂) < 2 * dg H v N₁) : SpreadProvider H W s₁ s₂ x := by
  intro F hF w hw
  have hdrop : ∀ v, ∀ T : Finset V, dg H v T ≤ dg (H \ F) v T + dg F v T := by
    intro v T
    unfold dg
    have hs : nbIn H v T ⊆ nbIn (H \ F) v T ∪ nbIn F v T := by
      intro z hz
      obtain ⟨hzT, hzH⟩ := mem_nbIn.1 hz
      by_cases hzF : s(v, z) ∈ F
      · exact mem_union_right _ (mem_nbIn.2 ⟨hzT, hzF⟩)
      · exact mem_union_left _ (mem_nbIn.2 ⟨hzT, mem_sdiff.2 ⟨hzH, hzF⟩⟩)
    exact (card_le_card hs).trans (card_union_le _ _)
  have hFle : ∀ v ∈ nbIn H x W, ∀ T ⊆ nbIn H x W, dg F v T ≤ s₁ := fun v hv T hT =>
    (card_le_card fun z hz => mem_nbIn.2 ⟨hT (mem_nbIn.1 hz).1, (mem_nbIn.1 hz).2⟩).trans (hF v hv)
  have hN₁ : N₁ ⊆ nbIn H x W := hN ▸ subset_union_left
  have hN₂ : N₂ ⊆ nbIn H x W := hN ▸ subset_union_right
  have h1' : ∀ v ∈ N₁, #N₂ + 2 * s₂ < 2 * dg (H \ F) v N₂ := fun v hv => by
    have := h1 v hv; have := hdrop v N₂; have := hFle v (hN₁ hv) N₂ hN₂; omega
  have h2' : ∀ v ∈ N₂, #N₁ + 2 * s₂ < 2 * dg (H \ F) v N₁ := fun v hv => by
    have := h2 v hv; have := hdrop v N₁; have := hFle v (hN₂ hv) N₁ hN₁; omega
  obtain ⟨f, hm1, hm2, hinv, hadj, hb⟩ := exists_bip_spread hdisj hcard h1' h2' w hw
  rw [hN] at hinv hadj hb
  refine ⟨f, fun a ha => ?_, hinv, fun a ha => mem_sdiff.1 (hadj a ha), hb⟩
  rw [← hN] at ha ⊢
  rcases mem_union.1 ha with h | h
  · exact mem_union_right _ (hm1 a h)
  · exact mem_union_left _ (hm2 a h)

/-- **The initial potential.** -/
theorem pot_empty_le {H : Finset (Sym2 V)} {U W : Finset V} {q : ℝ} (hq : 0 ≤ q) {D : ℕ}
    (hD : ∀ y ∈ W, dg H y U ≤ D) : pot H W q ∅ U ≤ #U * #W * (1 + q) ^ D := by
  have hu : ∀ x y, usedCnt H W ∅ x y = 0 := fun x y => by simp [usedCnt, dg, nbIn]
  unfold pot
  calc ∑ x ∈ U, ∑ y ∈ nbIn H x W, (2 : ℝ) ^ usedCnt H W ∅ x y * (1 + q) ^ dg H y U
      ≤ ∑ _x ∈ U, ∑ _y ∈ W, (1 + q) ^ D := by
        refine sum_le_sum fun x _ => ?_
        refine (sum_le_sum fun y hy => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (nbIn_subset _ _ _) fun _ _ _ => by positivity)
        rw [hu, pow_zero, one_mul]
        exact pow_le_pow_right₀ (by linarith) (hD y (nbIn_subset _ _ _ hy))
    _ = #U * #W * (1 + q) ^ D := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
        ring

/-- **Lemma 9.1 for triangles.** -/
theorem lemma91 {H : Finset (Sym2 V)} {U W : Finset V} {q : ℝ} {s₁ s₂ : ℕ} (hq : 0 ≤ q)
    (hsplit : ∀ x ∈ U, ∃ N₁ N₂ : Finset V, Disjoint N₁ N₂ ∧ N₁ ∪ N₂ = nbIn H x W ∧ #N₁ = #N₂ ∧
      (∀ v ∈ N₁, #N₂ + 2 * (s₁ + s₂) < 2 * dg H v N₂) ∧
      (∀ v ∈ N₂, #N₁ + 2 * (s₁ + s₂) < 2 * dg H v N₁))
    (hcodeg : ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' → (codeg H x x' W : ℝ) ≤ q * ((s₂ : ℝ) + 1))
    (hpot : pot H W q ∅ U < 2 ^ (s₁ + 1)) :
    ∃ fx : V → V → V, (∀ x ∈ U, IsPartner H (nbIn H x W) (fx x)) ∧
      ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' →
        Disjoint (pairEdges (nbIn H x W) (fx x)) (pairEdges (nbIn H x' W) (fx x')) := by
  obtain ⟨fx, h1, h2, -⟩ := sweep_process hq (fun x hx => by
      obtain ⟨N₁, N₂, a, b, c, d, e⟩ := hsplit x hx
      exact spreadProvider_of_bip a b c d e) hcodeg U subset_rfl ∅ hpot
  exact ⟨fx, h1, h2⟩

/-- A partner involution in a loopless graph is a perfect matching. -/
theorem isPM_pairEdges {H : Finset (Sym2 V)} {N : Finset V} {f : V → V}
    (hloop : ∀ e ∈ H, ¬ e.IsDiag) (hf : IsPartner H N f) : IsPM (pairEdges N f) N := by
  obtain ⟨hmap, hinv, hadj⟩ := hf
  refine ⟨fun e he => ?_, fun u hu => ⟨s(u, f u), ⟨mem_image.2 ⟨u, hu, rfl⟩,
    Sym2.mem_mk_left _ _⟩, ?_⟩⟩
  · obtain ⟨a, ha, rfl⟩ := mem_image.1 he
    refine ⟨hloop _ (hadj a ha), fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact ha
    · exact hmap _ ha
  · rintro e ⟨he, hue⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.1 he
    rcases Sym2.mem_iff.1 hue with rfl | rfl
    · rfl
    · rw [hinv a ha, Sym2.eq_swap]

/-- **Corollary 9.3 for triangles: the decomposition.** -/
theorem hasTriDecomp_stars {H : Finset (Sym2 V)} {U W : Finset V} (hUW : Disjoint U W)
    (hloop : ∀ e ∈ H, ¬ e.IsDiag) {fx : V → V → V}
    (hfx : ∀ x ∈ U, IsPartner H (nbIn H x W) (fx x))
    (hdisj : ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' →
      Disjoint (pairEdges (nbIn H x W) (fx x)) (pairEdges (nbIn H x' W) (fx x'))) :
    HasTriDecomp (U.biUnion fun x => star x (nbIn H x W) ∪ pairEdges (nbIn H x W) (fx x)) := by
  classical
  have hxN : ∀ x ∈ U, x ∉ nbIn H x W := fun x hx h =>
    disjoint_left.1 hUW hx (nbIn_subset _ _ _ h)
  have hMW : ∀ x ∈ U, ∀ e ∈ pairEdges (nbIn H x W) (fx x), ∀ v ∈ e, v ∈ W := by
    intro x hx e he v hv
    obtain ⟨a, ha, rfl⟩ := mem_image.1 he
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact nbIn_subset _ _ _ ha
    · exact nbIn_subset _ _ _ ((hfx x hx).1 a ha)
  refine HasTriDecomp.biUnion (fun x hx => hasTriDecomp_star_union (hxN x hx)
    (isPM_pairEdges hloop (hfx x hx))) ?_
  intro x hx x' hx' hne
  simp only [Function.onFun]
  refine disjoint_left.2 fun e h1 h2 => ?_
  rcases mem_union.1 h1 with h1 | h1 <;> rcases mem_union.1 h2 with h2 | h2
  · obtain ⟨u, hu, rfl⟩ := mem_star.1 h1
    obtain ⟨u', hu', he⟩ := mem_star.1 h2
    have huW := nbIn_subset _ _ _ hu
    have hu'W := nbIn_subset _ _ _ hu'
    rcases Sym2.eq_iff.1 he with ⟨h, -⟩ | ⟨h, -⟩
    · exact hne h
    · exact disjoint_left.1 hUW (mem_coe.1 hx) (h ▸ hu'W)
  · obtain ⟨u, -, rfl⟩ := mem_star.1 h1
    exact disjoint_left.1 hUW (mem_coe.1 hx) (hMW x' hx' _ h2 x (Sym2.mem_mk_left _ _))
  · obtain ⟨u, -, rfl⟩ := mem_star.1 h2
    exact disjoint_left.1 hUW (mem_coe.1 hx') (hMW x hx _ h1 x' (Sym2.mem_mk_left _ _))
  · exact disjoint_left.1 (hdisj x hx x' hx' hne) h1 h2

/-- **Corollary 9.3 for triangles: the degrees of the matching edges.** -/
theorem dg_matchings_le {H : Finset (Sym2 V)} {U W : Finset V} {fx : V → V → V}
    (hfx : ∀ x ∈ U, IsPartner H (nbIn H x W) (fx x)) (y : V) (T : Finset V) :
    dg (U.biUnion fun x => pairEdges (nbIn H x W) (fx x)) y T ≤ dg H y U := by
  unfold dg
  suffices hsub : nbIn (U.biUnion fun x => pairEdges (nbIn H x W) (fx x)) y T ⊆
      (nbIn H y U).image fun x => fx x y from (card_le_card hsub).trans card_image_le
  intro z hz
  obtain ⟨-, hz⟩ := mem_nbIn.1 hz
  obtain ⟨x, hx, he⟩ := mem_biUnion.1 hz
  obtain ⟨a, ha, hae⟩ := mem_image.1 he
  obtain ⟨hmap, hinv, -⟩ := hfx x hx
  refine mem_image.2 ⟨x, mem_nbIn.2 ⟨hx, ?_⟩, ?_⟩
  · rcases Sym2.eq_iff.1 hae with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · rw [Sym2.eq_swap]; exact (mem_nbIn.1 ha).2
    · rw [Sym2.eq_swap]; exact (mem_nbIn.1 (hmap a ha)).2
  · rcases Sym2.eq_iff.1 hae with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact hinv a ha

end BKLOT
