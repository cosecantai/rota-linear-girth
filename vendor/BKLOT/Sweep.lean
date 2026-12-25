/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.BipSpread

/-!
# The potential sweep: edge-disjoint perfect matchings of many neighbourhoods

We are given apices `x ∈ U` with neighbourhoods `N_x = N_H(x, W)`, pairwise codegrees
`|N_x ∩ N_{x'}| ≤ q (s₂ + 1)`, and for each apex a *provider* of spread perfect matchings: as long as
the edges `F` already used meet each vertex of `N_x` at most `s₁` times inside `N_x`, there is a
perfect matching of `N_x` in `H` avoiding `F` whose weight against any nonnegative weight is at
most `1/(s₂+1)` of the total. The apices are processed one at a time; the pessimistic estimator

`Φ(F, R) = ∑_{x ∈ R} ∑_{y ∈ N_x} 2 ^ (used degree of y inside N_x) · (1 + q) ^ d_H(y, R)`

does not increase, so if it starts below `2^{s₁+1}` every apex receives a perfect matching of its
neighbourhood, pairwise edge-disjointly. This is the deterministic replacement, from the author's
BKLO engine (`BKLO/SpreadMatching.lean`), of the random greedy choice in Lemma 9.1 of BKLOT; here
the provider is an abstract hypothesis, discharged by Hall's theorem in the tripartite case
(`BKLOT.exists_bip_spread`). Perfect matchings are presented as partner involutions.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {V : Type*} [DecidableEq V]

/-! ### The used-degree counter and the potential -/

/-- The number of edges of `F` at `y` inside the neighbourhood `N_H(x, W)`. -/
def usedCnt (H : Finset (Sym2 V)) (W : Finset V) (F : Finset (Sym2 V)) (x y : V) : ℕ :=
  dg F y (nbIn H x W)

/-- The pessimistic-estimator potential; `R` is the set of apices not yet processed. -/
noncomputable def pot (H : Finset (Sym2 V)) (W : Finset V) (q : ℝ) (F : Finset (Sym2 V))
    (R : Finset V) : ℝ :=
  ∑ x ∈ R, ∑ y ∈ nbIn H x W, (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R)

/-- The weight of a pair `(y, z)`: the potential mass of `y` over the remaining apices whose
neighbourhoods contain both. -/
noncomputable def wgt (H : Finset (Sym2 V)) (W : Finset V) (q : ℝ) (F : Finset (Sym2 V))
    (R' R : Finset V) (y z : V) : ℝ :=
  ∑ x ∈ R'.filter (fun x => y ∈ nbIn H x W ∧ z ∈ nbIn H x W),
    (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R)

theorem wgt_nonneg {H : Finset (Sym2 V)} {W : Finset V} {q : ℝ} (hq : 0 ≤ q)
    (F : Finset (Sym2 V)) (R' R : Finset V) (y z : V) : 0 ≤ wgt H W q F R' R y z :=
  sum_nonneg fun x _ => by positivity

theorem pow_usedCnt_le_pot {H : Finset (Sym2 V)} {W : Finset V} {q : ℝ} (hq : 0 ≤ q)
    {F : Finset (Sym2 V)} {R : Finset V} {x y : V} (hx : x ∈ R) (hy : y ∈ nbIn H x W) :
    (2 : ℝ) ^ (usedCnt H W F x y) ≤ pot H W q F R := by
  have hterm : (2 : ℝ) ^ (usedCnt H W F x y)
      ≤ (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) := by
    have h1 : (1 : ℝ) ≤ (1 + q) ^ (dg H y R) := one_le_pow₀ (by linarith)
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (usedCnt H W F x y)]
  refine hterm.trans ?_
  have hinner : (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R)
      ≤ ∑ z ∈ nbIn H x W, (2 : ℝ) ^ (usedCnt H W F x z) * (1 + q) ^ (dg H z R) :=
    single_le_sum (f := fun z => (2 : ℝ) ^ (usedCnt H W F x z) * (1 + q) ^ (dg H z R))
      (fun z _ => by positivity) hy
  refine hinner.trans ?_
  exact single_le_sum
    (f := fun x' => ∑ z ∈ nbIn H x' W, (2 : ℝ) ^ (usedCnt H W F x' z) * (1 + q) ^ (dg H z R))
    (fun x' _ => sum_nonneg fun z _ => by positivity) hx

theorem usedCnt_le_of_pot {H : Finset (Sym2 V)} {W : Finset V} {q : ℝ} (hq : 0 ≤ q)
    {F : Finset (Sym2 V)} {R : Finset V} {s : ℕ} (hpot : pot H W q F R < 2 ^ (s + 1))
    {x y : V} (hx : x ∈ R) (hy : y ∈ nbIn H x W) : usedCnt H W F x y ≤ s := by
  by_contra hcon
  push_neg at hcon
  have h1 : (2 : ℝ) ^ (s + 1) ≤ (2 : ℝ) ^ (usedCnt H W F x y) :=
    pow_le_pow_right₀ (by norm_num) hcon
  have h2 := pow_usedCnt_le_pot (F := F) hq hx hy
  linarith only [hpot, h1, h2]

/-! ### The step inequality -/

theorem nbIn_pairEdges_subset {N T : Finset V} {f : V → V} (hmap : ∀ a ∈ N, f a ∈ N)
    (hinv : ∀ a ∈ N, f (f a) = a) (y : V) :
    nbIn (pairEdges N f) y T ⊆ if y ∈ N ∧ f y ∈ T then {f y} else ∅ := by
  intro z hz
  obtain ⟨hzT, hz⟩ := mem_nbIn.1 hz
  obtain ⟨a, ha, hae⟩ := mem_image.1 hz
  have key : y ∈ N ∧ z = f y := by
    rcases Sym2.eq_iff.1 hae with ⟨rfl, rfl⟩ | ⟨h1, h2⟩
    · exact ⟨ha, rfl⟩
    · subst h2
      exact ⟨hmap a ha, by rw [hinv a ha]; exact h1.symm⟩
  obtain ⟨hyN, rfl⟩ := key
  rw [if_pos ⟨hyN, hzT⟩]
  exact mem_singleton_self _

/-- The used degree grows by at most one, and only at vertices matched inside `N_x`. -/
theorem usedCnt_union_le {H : Finset (Sym2 V)} {W : Finset V} (F : Finset (Sym2 V))
    {N : Finset V} {f : V → V} (hmap : ∀ a ∈ N, f a ∈ N) (hinv : ∀ a ∈ N, f (f a) = a)
    (x y : V) :
    usedCnt H W (F ∪ pairEdges N f) x y ≤ usedCnt H W F x y +
      (if y ∈ N ∧ f y ∈ nbIn H x W then 1 else 0) := by
  unfold usedCnt dg
  have hsub : nbIn (F ∪ pairEdges N f) y (nbIn H x W) ⊆
      nbIn F y (nbIn H x W) ∪ nbIn (pairEdges N f) y (nbIn H x W) := by
    intro z hz
    obtain ⟨hzT, hz⟩ := mem_nbIn.1 hz
    rcases mem_union.1 hz with h | h
    · exact mem_union_left _ (mem_nbIn.2 ⟨hzT, h⟩)
    · exact mem_union_right _ (mem_nbIn.2 ⟨hzT, h⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine (card_le_card (nbIn_pairEdges_subset hmap hinv y)).trans ?_
  split_ifs <;> simp

theorem nbIn_erase (H : Finset (Sym2 V)) (R : Finset V) (x₀ y : V) :
    nbIn H y (R.erase x₀) = (nbIn H y R).erase x₀ := by
  ext z
  simp only [mem_nbIn, mem_erase]
  tauto

theorem dg_erase_of_mem_nbIn {H : Finset (Sym2 V)} {W R : Finset V} {x₀ y : V}
    (hx₀ : x₀ ∈ R) (hy : y ∈ nbIn H x₀ W) : dg H y R = dg H y (R.erase x₀) + 1 := by
  have hmem : x₀ ∈ nbIn H y R :=
    mem_nbIn.2 ⟨hx₀, by rw [Sym2.eq_swap]; exact (mem_nbIn.1 hy).2⟩
  rw [dg, dg, nbIn_erase, card_erase_of_mem hmem]
  have : 1 ≤ #(nbIn H y R) := card_pos.2 ⟨x₀, hmem⟩
  omega

theorem dg_erase_of_notMem_nbIn {H : Finset (Sym2 V)} {W R : Finset V} {x₀ y : V}
    (hyW : y ∈ W) (hy : y ∉ nbIn H x₀ W) : dg H y (R.erase x₀) = dg H y R := by
  have hmem : x₀ ∉ nbIn H y R := by
    intro hc
    exact hy (mem_nbIn.2 ⟨hyW, by rw [Sym2.eq_swap]; exact (mem_nbIn.1 hc).2⟩)
  rw [dg, dg, nbIn_erase, erase_eq_of_notMem hmem]

theorem pot_step_mem_term {H : Finset (Sym2 V)} {W : Finset V} {q : ℝ}
    {F : Finset (Sym2 V)} {R : Finset V} {x₀ x y : V} {f : V → V} (hx₀ : x₀ ∈ R)
    (hmap : ∀ a ∈ nbIn H x₀ W, f a ∈ nbIn H x₀ W) (hinv : ∀ a ∈ nbIn H x₀ W, f (f a) = a)
    (hq : 0 ≤ q) (hy0 : y ∈ nbIn H x₀ W) :
    (1 + q) * ((2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y)
        * (1 + q) ^ (dg H y (R.erase x₀)))
      ≤ ((2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R))
        + (if f y ∈ nbIn H x W then
            (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) else 0) := by
  have hd : dg H y R = dg H y (R.erase x₀) + 1 := dg_erase_of_mem_nbIn hx₀ hy0
  have hu := usedCnt_union_le (H := H) (W := W) F hmap hinv x y
  have hpow : (0 : ℝ) < (1 + q) ^ (dg H y (R.erase x₀)) := by positivity
  have h1q : (0 : ℝ) ≤ 1 + q := by linarith only [hq]
  by_cases hf : f y ∈ nbIn H x W
  · rw [if_pos hf, hd, pow_succ]
    rw [if_pos ⟨hy0, hf⟩] at hu
    have h2 : (2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y)
        ≤ 2 * 2 ^ (usedCnt H W F x y) := by
      calc (2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y)
          ≤ (2 : ℝ) ^ (usedCnt H W F x y + 1) := pow_le_pow_right₀ (by norm_num) hu
        _ = 2 * 2 ^ (usedCnt H W F x y) := by rw [pow_succ]; ring
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hpow.le) h1q
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) (usedCnt H W F x y)]
  · rw [if_neg hf, hd, pow_succ]
    rw [if_neg (fun h => hf h.2)] at hu
    have h2 : (2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y)
        ≤ 2 ^ (usedCnt H W F x y) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h4 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 hpow.le) h1q
    nlinarith

theorem pot_step_notMem_term {H : Finset (Sym2 V)} {W : Finset V} {q : ℝ}
    {F : Finset (Sym2 V)} {R : Finset V} {x₀ x y : V} {f : V → V}
    (hmap : ∀ a ∈ nbIn H x₀ W, f a ∈ nbIn H x₀ W) (hinv : ∀ a ∈ nbIn H x₀ W, f (f a) = a)
    (hq : 0 ≤ q) (hy : y ∈ nbIn H x W) (hy0 : y ∉ nbIn H x₀ W) :
    (2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y) * (1 + q) ^ (dg H y (R.erase x₀))
      ≤ (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) := by
  have hyW : y ∈ W := nbIn_subset H x W hy
  have hd : dg H y (R.erase x₀) = dg H y R := dg_erase_of_notMem_nbIn hyW hy0
  have hu := usedCnt_union_le (H := H) (W := W) F hmap hinv x y
  rw [if_neg (fun h => hy0 h.1)] at hu
  rw [hd]
  have h2 : (2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y)
      ≤ (2 : ℝ) ^ (usedCnt H W F x y) := pow_le_pow_right₀ (by norm_num) (by omega)
  exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) _)

theorem sum_wgt_partner_eq (H : Finset (Sym2 V)) (W : Finset V) (q : ℝ) (F : Finset (Sym2 V))
    (R' R : Finset V) (x₀ : V) (f : V → V) :
    ∑ y ∈ nbIn H x₀ W, wgt H W q F R' R y (f y)
      = ∑ x ∈ R', ∑ y ∈ (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W),
          (if f y ∈ nbIn H x W then
            (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) else 0) := by
  classical
  have h1 : ∀ y : V, wgt H W q F R' R y (f y)
      = ∑ x ∈ R', (if y ∈ nbIn H x W ∧ f y ∈ nbIn H x W then
          (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) else 0) := by
    intro y; rw [wgt, sum_filter]
  simp_rw [h1]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hset : (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W)
      = (nbIn H x₀ W).filter (fun y => y ∈ nbIn H x W) := by
    ext y; simp only [mem_filter]; tauto
  rw [hset, sum_filter]
  refine sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ nbIn H x W <;> simp [h]

theorem sum_sum_wgt_eq (H : Finset (Sym2 V)) (W : Finset V) (q : ℝ) (F : Finset (Sym2 V))
    (R' R : Finset V) (x₀ : V) :
    ∑ y ∈ nbIn H x₀ W, ∑ z ∈ nbIn H x₀ W, wgt H W q F R' R y z
      = ∑ x ∈ R', (codeg H x x₀ W : ℝ) *
          ∑ y ∈ (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W),
            (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) := by
  classical
  have h1 : ∀ y z : V, wgt H W q F R' R y z
      = ∑ x ∈ R', (if y ∈ nbIn H x W ∧ z ∈ nbIn H x W then
          (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) else 0) := by
    intro y z; rw [wgt, sum_filter]
  simp_rw [h1]
  have hswap : ∀ y : V, ∑ z ∈ nbIn H x₀ W, ∑ x ∈ R',
      (if y ∈ nbIn H x W ∧ z ∈ nbIn H x W then
        (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) else 0)
      = ∑ x ∈ R', ∑ z ∈ nbIn H x₀ W,
      (if y ∈ nbIn H x W ∧ z ∈ nbIn H x W then
        (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) else 0) := fun _ => sum_comm
  simp_rw [hswap]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  have hinner : ∀ y : V, ∑ z ∈ nbIn H x₀ W,
      (if y ∈ nbIn H x W ∧ z ∈ nbIn H x W then
        (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) else 0)
      = if y ∈ nbIn H x W then
          (codeg H x x₀ W : ℝ) * ((2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R))
        else 0 := by
    intro y
    by_cases hyx : y ∈ nbIn H x W
    · simp only [hyx, true_and, if_true]
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      congr 2
      have hs : (nbIn H x₀ W).filter (fun z => z ∈ nbIn H x W) = nbIn H x W ∩ nbIn H x₀ W := by
        ext z; simp only [mem_filter, mem_inter]; tauto
      rw [hs, codeg]
    · simp [hyx]
  simp_rw [hinner]
  have hset : (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W)
      = (nbIn H x₀ W).filter (fun y => y ∈ nbIn H x W) := by
    ext y; simp only [mem_filter]; tauto
  rw [hset, ← sum_filter, mul_sum]

theorem pot_step_mem_sum {β q : ℝ} (hq : 0 ≤ q) {H : Finset (Sym2 V)} {W R : Finset V}
    {x₀ : V} (hx₀ : x₀ ∈ R) {F : Finset (Sym2 V)} {f : V → V}
    (hmap : ∀ a ∈ nbIn H x₀ W, f a ∈ nbIn H x₀ W) (hinv : ∀ a ∈ nbIn H x₀ W, f (f a) = a)
    (hbound : ∑ y ∈ nbIn H x₀ W, wgt H W q F (R.erase x₀) R y (f y)
      ≤ β * ∑ y ∈ nbIn H x₀ W, ∑ z ∈ nbIn H x₀ W, wgt H W q F (R.erase x₀) R y z)
    (hcodeg : ∀ x ∈ R.erase x₀, β * (codeg H x x₀ W : ℝ) ≤ q) :
    ∑ x ∈ R.erase x₀, ∑ y ∈ (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W),
        (2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y)
          * (1 + q) ^ (dg H y (R.erase x₀))
      ≤ ∑ x ∈ R.erase x₀, ∑ y ∈ (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W),
          (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) := by
  classical
  have h1q : (0 : ℝ) < 1 + q := by linarith only [hq]
  set A : ℝ := ∑ x ∈ R.erase x₀, ∑ y ∈ (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W),
      (2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y)
        * (1 + q) ^ (dg H y (R.erase x₀)) with hA
  set S : V → ℝ := fun x => ∑ y ∈ (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W),
      (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) with hS
  set T : ℝ := ∑ x ∈ R.erase x₀, S x with hT
  set IP : ℝ := ∑ x ∈ R.erase x₀, ∑ y ∈ (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W),
      (if f y ∈ nbIn H x W then
        (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) else 0) with hIP
  have hSnonneg : ∀ x : V, 0 ≤ S x := fun x => sum_nonneg fun y _ => by positivity
  have hstep1 : (1 + q) * A ≤ T + IP := by
    rw [hA, mul_sum, hT, hIP, ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    rw [mul_sum, hS, ← sum_add_distrib]
    refine sum_le_sum fun y hy => ?_
    exact pot_step_mem_term hx₀ hmap hinv hq (mem_filter.1 hy).2
  have hIPeq : IP = ∑ y ∈ nbIn H x₀ W, wgt H W q F (R.erase x₀) R y (f y) := by
    rw [hIP]
    exact (sum_wgt_partner_eq H W q F (R.erase x₀) R x₀ f).symm
  have hIPle : IP ≤ q * T := by
    rw [hIPeq]
    refine hbound.trans ?_
    rw [sum_sum_wgt_eq H W q F (R.erase x₀) R x₀, hT, mul_sum, mul_sum]
    refine sum_le_sum fun x hx => ?_
    have h1 : β * ((codeg H x x₀ W : ℝ) * S x) = (β * (codeg H x x₀ W : ℝ)) * S x := by ring
    rw [hS] at h1 ⊢
    rw [h1]
    exact mul_le_mul_of_nonneg_right (hcodeg x hx) (by rw [← hS]; exact hSnonneg x)
  have hfin : (1 + q) * A ≤ (1 + q) * T := by linarith only [hstep1, hIPle]
  exact le_of_mul_le_mul_left hfin h1q

/-- **The pessimistic estimator does not increase.** -/
theorem pot_step {β q : ℝ} (hq : 0 ≤ q) {H : Finset (Sym2 V)} {W : Finset V} {R : Finset V}
    {x₀ : V} (hx₀ : x₀ ∈ R) {F : Finset (Sym2 V)} {f : V → V}
    (hmap : ∀ a ∈ nbIn H x₀ W, f a ∈ nbIn H x₀ W) (hinv : ∀ a ∈ nbIn H x₀ W, f (f a) = a)
    (hbound : ∑ y ∈ nbIn H x₀ W, wgt H W q F (R.erase x₀) R y (f y)
      ≤ β * ∑ y ∈ nbIn H x₀ W, ∑ z ∈ nbIn H x₀ W, wgt H W q F (R.erase x₀) R y z)
    (hcodeg : ∀ x ∈ R.erase x₀, β * (codeg H x x₀ W : ℝ) ≤ q) :
    pot H W q (F ∪ pairEdges (nbIn H x₀ W) f) (R.erase x₀) ≤ pot H W q F R := by
  classical
  have hA1 := pot_step_mem_sum hq hx₀ hmap hinv hbound hcodeg
  have hA2 : ∑ x ∈ R.erase x₀, ∑ y ∈ (nbIn H x W).filter (fun y => y ∉ nbIn H x₀ W),
        (2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y)
          * (1 + q) ^ (dg H y (R.erase x₀))
      ≤ ∑ x ∈ R.erase x₀, ∑ y ∈ (nbIn H x W).filter (fun y => y ∉ nbIn H x₀ W),
          (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y hy => ?_
    obtain ⟨hy1, hy2⟩ := mem_filter.1 hy
    exact pot_step_notMem_term hmap hinv hq hy1 hy2
  calc pot H W q (F ∪ pairEdges (nbIn H x₀ W) f) (R.erase x₀)
      = (∑ x ∈ R.erase x₀, ∑ y ∈ (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W),
            (2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y)
              * (1 + q) ^ (dg H y (R.erase x₀)))
          + ∑ x ∈ R.erase x₀, ∑ y ∈ (nbIn H x W).filter (fun y => y ∉ nbIn H x₀ W),
            (2 : ℝ) ^ (usedCnt H W (F ∪ pairEdges (nbIn H x₀ W) f) x y)
              * (1 + q) ^ (dg H y (R.erase x₀)) := by
        rw [pot, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => (sum_filter_add_sum_filter_not _ _ _).symm
    _ ≤ (∑ x ∈ R.erase x₀, ∑ y ∈ (nbIn H x W).filter (fun y => y ∈ nbIn H x₀ W),
            (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R))
          + ∑ x ∈ R.erase x₀, ∑ y ∈ (nbIn H x W).filter (fun y => y ∉ nbIn H x₀ W),
            (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) := add_le_add hA1 hA2
    _ = ∑ x ∈ R.erase x₀, ∑ y ∈ nbIn H x W,
            (2 : ℝ) ^ (usedCnt H W F x y) * (1 + q) ^ (dg H y R) := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun x _ => sum_filter_add_sum_filter_not _ _ _
    _ ≤ pot H W q F R := by
        rw [pot]
        exact sum_le_sum_of_subset_of_nonneg (erase_subset _ _)
          (fun x _ _ => sum_nonneg fun y _ => by positivity)

/-! ### The sweep -/

/-- A provider of spread perfect matchings for the neighbourhood of `x`. -/
def SpreadProvider (H : Finset (Sym2 V)) (W : Finset V) (s₁ s₂ : ℕ) (x : V) : Prop :=
  ∀ F : Finset (Sym2 V), (∀ y ∈ nbIn H x W, dg F y (nbIn H x W) ≤ s₁) →
    ∀ w : V → V → ℝ, (∀ y z, 0 ≤ w y z) → ∃ f : V → V,
      (∀ a ∈ nbIn H x W, f a ∈ nbIn H x W) ∧ (∀ a ∈ nbIn H x W, f (f a) = a) ∧
      (∀ a ∈ nbIn H x W, s(a, f a) ∈ H ∧ s(a, f a) ∉ F) ∧
      ∑ y ∈ nbIn H x W, w y (f y) ≤
        (1 / ((s₂ : ℝ) + 1)) * ∑ y ∈ nbIn H x W, ∑ z ∈ nbIn H x W, w y z

/-- The data of a perfect matching of `N_x` as a partner involution. -/
def IsPartner (H : Finset (Sym2 V)) (N : Finset V) (f : V → V) : Prop :=
  (∀ a ∈ N, f a ∈ N) ∧ (∀ a ∈ N, f (f a) = a) ∧ ∀ a ∈ N, s(a, f a) ∈ H

/-- **The sequential selection.** -/
theorem sweep_process {H : Finset (Sym2 V)} {U W : Finset V} {q : ℝ} {s₁ s₂ : ℕ} (hq : 0 ≤ q)
    (hprov : ∀ x ∈ U, SpreadProvider H W s₁ s₂ x)
    (hcodeg : ∀ x ∈ U, ∀ x' ∈ U, x ≠ x' → (codeg H x x' W : ℝ) ≤ q * ((s₂ : ℝ) + 1)) :
    ∀ R : Finset V, R ⊆ U → ∀ F : Finset (Sym2 V), pot H W q F R < 2 ^ (s₁ + 1) →
      ∃ fx : V → V → V, (∀ x ∈ R, IsPartner H (nbIn H x W) (fx x)) ∧
        (∀ x ∈ R, ∀ x' ∈ R, x ≠ x' →
          Disjoint (pairEdges (nbIn H x W) (fx x)) (pairEdges (nbIn H x' W) (fx x'))) ∧
        (∀ x ∈ R, Disjoint (pairEdges (nbIn H x W) (fx x)) F) := by
  classical
  intro R
  induction R using Finset.strongInduction with
  | _ R ih =>
    intro hRU F hpot
    rcases R.eq_empty_or_nonempty with rfl | hRne
    · exact ⟨fun _ => id, by simp, by simp, by simp⟩
    obtain ⟨x₀, hx₀⟩ := hRne
    have hx₀U : x₀ ∈ U := hRU hx₀
    set N₀ : Finset V := nbIn H x₀ W with hN₀
    have hused : ∀ v ∈ N₀, dg F v N₀ ≤ s₁ := fun v hv => usedCnt_le_of_pot hq hpot hx₀ hv
    obtain ⟨f, hmap, hinv, hadj, hwbound⟩ := hprov x₀ hx₀U F hused
      (fun y z => wgt H W q F (R.erase x₀) R y z) (fun y z => wgt_nonneg hq _ _ _ _ _)
    have hMF : Disjoint (pairEdges N₀ f) F := by
      refine disjoint_left.2 fun e he heF => ?_
      obtain ⟨a, ha, rfl⟩ := mem_image.1 he
      exact (hadj a ha).2 heF
    have hbeta : ∀ x ∈ R.erase x₀, (1 / ((s₂ : ℝ) + 1)) * (codeg H x x₀ W : ℝ) ≤ q := by
      intro x hx
      have h1 := hcodeg x (hRU (mem_of_mem_erase hx)) x₀ hx₀U (ne_of_mem_erase hx)
      have hpos : (0 : ℝ) < (s₂ : ℝ) + 1 := by positivity
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hpos]
      exact h1
    have hstep : pot H W q (F ∪ pairEdges N₀ f) (R.erase x₀) ≤ pot H W q F R :=
      pot_step hq hx₀ hmap hinv hwbound hbeta
    obtain ⟨fx, hgood, hpair, hdisj⟩ := ih (R.erase x₀) (erase_ssubset hx₀)
      (fun z hz => hRU (mem_of_mem_erase hz)) (F ∪ pairEdges N₀ f) (lt_of_le_of_lt hstep hpot)
    refine ⟨Function.update fx x₀ f, fun x hx => ?_, fun x hx y hy hxy => ?_, fun x hx => ?_⟩
    · by_cases hxx : x = x₀
      · subst hxx
        rw [Function.update_self]
        exact ⟨hmap, hinv, fun a ha => (hadj a ha).1⟩
      · rw [Function.update_of_ne hxx]
        exact hgood x (mem_erase.2 ⟨hxx, hx⟩)
    · by_cases hxx : x = x₀
      · subst hxx
        have hyE : y ∈ R.erase x := mem_erase.2 ⟨fun h => hxy h.symm, hy⟩
        rw [Function.update_self, Function.update_of_ne (fun h => hxy h.symm)]
        exact ((hdisj y hyE).mono_right subset_union_right).symm
      · by_cases hyy : y = x₀
        · subst hyy
          have hxE : x ∈ R.erase y := mem_erase.2 ⟨hxx, hx⟩
          rw [Function.update_self, Function.update_of_ne hxx]
          exact (hdisj x hxE).mono_right subset_union_right
        · rw [Function.update_of_ne hxx, Function.update_of_ne hyy]
          exact hpair x (mem_erase.2 ⟨hxx, hx⟩) y (mem_erase.2 ⟨hyy, hy⟩) hxy
    · by_cases hxx : x = x₀
      · subst hxx
        rw [Function.update_self]
        exact hMF
      · rw [Function.update_of_ne hxx]
        exact (hdisj x (mem_erase.2 ⟨hxx, hx⟩)).mono_right subset_union_left

end BKLOT
