/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Reserve
public import BKLOT.Vendor.BipartiteMatching

/-!
# Spread perfect matchings of a bipartite graph

Let `N₁, N₂` be disjoint sets of the same size, and let every vertex of `N₁` be joined by `A` to more
than `|N₂|/2 + t` vertices of `N₂`, and vice versa. Then there are `t + 1` pairwise edge-disjoint
perfect matchings between `N₁` and `N₂` in `A` (Hall's theorem applied `t + 1` times: removing a
perfect matching lowers every degree by at most one), so for every nonnegative weight `w` one of
them, presented as a partner involution `f` of `N₁ ∪ N₂`, has weight at most a `1/(t + 1)` fraction
of the total weight of the pairs of `A`.

This is the bipartite counterpart of `BKLO.exists_spread_involution` (the author's BKLO engine,
where Dirac's theorem plays the role of Hall's): it is the single input of the deterministic
potential sweep that replaces the random greedy choice in the proof of Lemma 9.1 of BKLOT.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {V : Type*} [DecidableEq V]

/-- The edges of a partner function on `N`. -/
def pairEdges (N : Finset V) (f : V → V) : Finset (Sym2 V) := N.image fun a => s(a, f a)

theorem nbIn_sdiff_pairEdges {N : Finset V} {A : Finset (Sym2 V)} {f : V → V}
    (hinv : ∀ a ∈ N, f (f a) = a) {y : V} (hy : y ∈ N) {T : Finset V} (hT : T ⊆ N) :
    nbIn (A \ pairEdges N f) y T = (nbIn A y T).erase (f y) := by
  ext z
  simp only [mem_nbIn, mem_erase, mem_sdiff, pairEdges, mem_image]
  constructor
  · rintro ⟨hzT, hzA, hzE⟩
    refine ⟨?_, hzT, hzA⟩
    intro hzf
    exact hzE ⟨y, hy, by rw [hzf]⟩
  · rintro ⟨hzf, hzT, hzA⟩
    refine ⟨hzT, hzA, ?_⟩
    rintro ⟨a, ha, hae⟩
    rcases Sym2.eq_iff.1 hae with ⟨rfl, rfl⟩ | ⟨rfl, hfa⟩
    · exact hzf rfl
    · exact hzf (by rw [← hfa, hinv a ha])

/-- **A perfect matching as a partner involution**, from Hall's theorem. -/
theorem exists_bip_involution {N₁ N₂ : Finset V} (hdisj : Disjoint N₁ N₂) (hcard : #N₁ = #N₂)
    {A : Finset (Sym2 V)} (h1 : ∀ v ∈ N₁, #N₂ < 2 * dg A v N₂)
    (h2 : ∀ v ∈ N₂, #N₁ < 2 * dg A v N₁) :
    ∃ f : V → V, (∀ a ∈ N₁, f a ∈ N₂) ∧ (∀ a ∈ N₂, f a ∈ N₁) ∧ (∀ a ∈ N₁ ∪ N₂, f (f a) = a) ∧
      ∀ a ∈ N₁ ∪ N₂, s(a, f a) ∈ A := by
  classical
  obtain ⟨g, hgmap, hgadj, hginj⟩ := BKLO.exists_matching_of_half_degree (A := N₁) (B := N₂)
    (r := fun a b => s(a, b) ∈ A) hcard
    (fun a ha => by simpa [dg, nbIn] using h1 a ha)
    (fun b hb => by
      have := h2 b hb
      simp only [dg, nbIn] at this
      have e : (N₁.filter fun z => s(b, z) ∈ A) = N₁.filter fun a => s(a, b) ∈ A := by
        ext z; simp [Sym2.eq_swap]
      rwa [e] at this)
  have himg : N₁.image g = N₂ :=
    eq_of_subset_of_card_le (fun b hb => by
      obtain ⟨a, ha, rfl⟩ := mem_image.1 hb; exact hgmap a ha)
      (by rw [card_image_of_injOn hginj, hcard])
  have hsurj : ∀ b ∈ N₂, ∃ a ∈ N₁, g a = b := fun b hb => by
    rw [← himg] at hb; exact mem_image.1 hb
  let f : V → V := fun v => if v ∈ N₁ then g v else
    if h : ∃ a ∈ N₁, g a = v then h.choose else v
  have hf1 : ∀ a ∈ N₁, f a = g a := fun a ha => by simp only [f, if_pos ha]
  have hf2 : ∀ b ∈ N₂, f b ∈ N₁ ∧ g (f b) = b := fun b hb => by
    have hbN : b ∉ N₁ := fun h => disjoint_left.1 hdisj h hb
    have hex := hsurj b hb
    simp only [f, if_neg hbN, dif_pos hex]
    exact hex.choose_spec
  refine ⟨f, fun a ha => by rw [hf1 a ha]; exact hgmap a ha, fun b hb => (hf2 b hb).1,
    fun a ha => ?_, fun a ha => ?_⟩
  · rcases mem_union.1 ha with ha | ha
    · rw [hf1 a ha]
      obtain ⟨hm, hg⟩ := hf2 (g a) (hgmap a ha)
      exact hginj hm ha hg
    · obtain ⟨hm, hg⟩ := hf2 a ha
      rw [hf1 _ hm, hg]
  · rcases mem_union.1 ha with ha | ha
    · rw [hf1 a ha]; exact hgadj a ha
    · obtain ⟨hm, hg⟩ := hf2 a ha
      have := hgadj _ hm
      rw [hg, Sym2.eq_swap] at this
      exact this

/-- **Spread bipartite perfect matchings (the inductive form).** -/
theorem exists_bip_spread_aux {N₁ N₂ : Finset V} (hdisj : Disjoint N₁ N₂) (hcard : #N₁ = #N₂)
    (w : V → V → ℝ) (hw : ∀ y z, 0 ≤ w y z) :
    ∀ (t : ℕ) (A : Finset (Sym2 V)), (∀ v ∈ N₁, #N₂ + 2 * t < 2 * dg A v N₂) →
      (∀ v ∈ N₂, #N₁ + 2 * t < 2 * dg A v N₁) →
      ∃ f : V → V, (∀ a ∈ N₁, f a ∈ N₂) ∧ (∀ a ∈ N₂, f a ∈ N₁) ∧
        (∀ a ∈ N₁ ∪ N₂, f (f a) = a) ∧ (∀ a ∈ N₁ ∪ N₂, s(a, f a) ∈ A) ∧
        ((t : ℝ) + 1) * ∑ y ∈ N₁ ∪ N₂, w y (f y) ≤
          ∑ y ∈ N₁ ∪ N₂, ∑ z ∈ nbIn A y (N₁ ∪ N₂), w y z := by
  classical
  intro t
  induction t with
  | zero =>
    intro A h1 h2
    obtain ⟨f, hm1, hm2, hinv, hadj⟩ := exists_bip_involution (A := A) hdisj hcard
      (fun v hv => by have := h1 v hv; omega) (fun v hv => by have := h2 v hv; omega)
    refine ⟨f, hm1, hm2, hinv, hadj, ?_⟩
    rw [Nat.cast_zero, zero_add, one_mul]
    refine sum_le_sum fun y hy => ?_
    have hfy : f y ∈ N₁ ∪ N₂ := by
      rcases mem_union.1 hy with h | h
      · exact mem_union_right _ (hm1 y h)
      · exact mem_union_left _ (hm2 y h)
    exact single_le_sum (f := fun z => w y z) (fun z _ => hw y z) (mem_nbIn.2 ⟨hfy, hadj y hy⟩)
  | succ t ih =>
    intro A h1 h2
    obtain ⟨f₀, hm1, hm2, hinv0, hadj0⟩ := exists_bip_involution (A := A) hdisj hcard
      (fun v hv => by have := h1 v hv; omega) (fun v hv => by have := h2 v hv; omega)
    set P := pairEdges (N₁ ∪ N₂) f₀ with hP
    have hdrop : ∀ v ∈ N₁ ∪ N₂, ∀ T ⊆ N₁ ∪ N₂, dg A v T ≤ dg (A \ P) v T + 1 := by
      intro v hv T hT
      unfold dg
      rw [nbIn_sdiff_pairEdges hinv0 hv hT]
      exact Nat.le_succ_of_pred_le pred_card_le_card_erase
    have h1' : ∀ v ∈ N₁, #N₂ + 2 * t < 2 * dg (A \ P) v N₂ := fun v hv => by
      have := h1 v hv
      have := hdrop v (mem_union_left _ hv) N₂ subset_union_right
      omega
    have h2' : ∀ v ∈ N₂, #N₁ + 2 * t < 2 * dg (A \ P) v N₁ := fun v hv => by
      have := h2 v hv
      have := hdrop v (mem_union_right _ hv) N₁ subset_union_left
      omega
    obtain ⟨f₁, hm1', hm2', hinv1, hadj1, hb1⟩ := ih (A \ P) h1' h2'
    have hf₀mem : ∀ y ∈ N₁ ∪ N₂, f₀ y ∈ N₁ ∪ N₂ := fun y hy => by
      rcases mem_union.1 hy with h | h
      · exact mem_union_right _ (hm1 y h)
      · exact mem_union_left _ (hm2 y h)
    have hsplit : ∑ y ∈ N₁ ∪ N₂, ∑ z ∈ nbIn (A \ P) y (N₁ ∪ N₂), w y z =
        (∑ y ∈ N₁ ∪ N₂, ∑ z ∈ nbIn A y (N₁ ∪ N₂), w y z) - ∑ y ∈ N₁ ∪ N₂, w y (f₀ y) := by
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun y hy => ?_
      rw [nbIn_sdiff_pairEdges hinv0 hy subset_rfl,
        sum_erase_eq_sub (mem_nbIn.2 ⟨hf₀mem y hy, hadj0 y hy⟩)]
    rw [hsplit] at hb1
    have htpos : (0 : ℝ) ≤ (t : ℝ) + 1 := by positivity
    by_cases hcmp : ∑ y ∈ N₁ ∪ N₂, w y (f₀ y) ≤ ∑ y ∈ N₁ ∪ N₂, w y (f₁ y)
    · refine ⟨f₀, hm1, hm2, hinv0, hadj0, ?_⟩
      have h5 := mul_le_mul_of_nonneg_left hcmp htpos
      push_cast
      linarith only [hb1, h5]
    · push_neg at hcmp
      refine ⟨f₁, hm1', hm2', hinv1, fun a ha => (mem_sdiff.1 (hadj1 a ha)).1, ?_⟩
      push_cast
      linarith only [hb1, hcmp]

/-- **Spread bipartite perfect matchings.** For every nonnegative weight some perfect matching
between `N₁` and `N₂` in `A`, as a partner involution `f`, has weight at most `1/(t+1)` of the
total weight. -/
theorem exists_bip_spread {N₁ N₂ : Finset V} (hdisj : Disjoint N₁ N₂) (hcard : #N₁ = #N₂)
    {A : Finset (Sym2 V)} {t : ℕ} (h1 : ∀ v ∈ N₁, #N₂ + 2 * t < 2 * dg A v N₂)
    (h2 : ∀ v ∈ N₂, #N₁ + 2 * t < 2 * dg A v N₁) (w : V → V → ℝ) (hw : ∀ y z, 0 ≤ w y z) :
    ∃ f : V → V, (∀ a ∈ N₁, f a ∈ N₂) ∧ (∀ a ∈ N₂, f a ∈ N₁) ∧
      (∀ a ∈ N₁ ∪ N₂, f (f a) = a) ∧ (∀ a ∈ N₁ ∪ N₂, s(a, f a) ∈ A) ∧
      ∑ y ∈ N₁ ∪ N₂, w y (f y) ≤
        (1 / ((t : ℝ) + 1)) * ∑ y ∈ N₁ ∪ N₂, ∑ z ∈ N₁ ∪ N₂, w y z := by
  obtain ⟨f, hm1, hm2, hinv, hadj, hb⟩ := exists_bip_spread_aux hdisj hcard w hw t A h1 h2
  refine ⟨f, hm1, hm2, hinv, hadj, ?_⟩
  have hmono : ∑ y ∈ N₁ ∪ N₂, ∑ z ∈ nbIn A y (N₁ ∪ N₂), w y z ≤
      ∑ y ∈ N₁ ∪ N₂, ∑ z ∈ N₁ ∪ N₂, w y z :=
    sum_le_sum fun y _ => sum_le_sum_of_subset_of_nonneg (nbIn_subset A y _) fun z _ _ => hw y z
  have hpos : (0 : ℝ) < (t : ℝ) + 1 := by positivity
  rw [one_div_mul_eq_div, le_div_iff₀ hpos]
  linarith only [hb, hmono]

end BKLOT
