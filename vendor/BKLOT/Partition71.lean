/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Vendor.BalancedParts
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.List.GetD

/-!
# Equitable splits with proportional degrees (towards Proposition 7.1 of BKLOT)

A finite set `A` of vertices of a graph `G` is split into `k` parts of equitable sizes
`⌊|A|/k⌋` and `⌈|A|/k⌉` so that every vertex `v` of a prescribed set `S` has, in every part
`Q`, its proportional share `d(v, A)·|Q|/|A|` of neighbours, up to `θ|A|`. This is `BKLO.exists_balanced_parts` (the
two-sided moment bound for uniformly random subsets, vendored in `BKLOT/Vendor`) applied to the
neighbourhoods and the non-neighbourhoods inside `A` of all vertices; applied to each class of a
tripartite graph it gives the `k`-partitions of Proposition 7.1.
-/

@[expose] public section

open Finset

namespace BKLOT

/-- The equitable sizes of a split of `N` points into `k` parts, in non-decreasing order. -/
def eqSizes (N k : ℕ) : List ℕ :=
  List.replicate (k - N % k) (N / k) ++ List.replicate (N % k) (N / k + 1)

theorem eqSizes_sum (N : ℕ) {k : ℕ} (hk : 0 < k) : (eqSizes N k).sum = N := by
  rw [eqSizes, List.sum_append, List.sum_replicate, List.sum_replicate, smul_eq_mul, smul_eq_mul]
  have h1 := Nat.div_add_mod N k
  have hr := Nat.mod_lt N hk
  generalize N % k = r at h1 hr ⊢
  generalize N / k = q at h1 ⊢
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hr.le
  rw [Nat.add_sub_cancel_left]
  nlinarith [h1]

theorem eqSizes_length (N : ℕ) {k : ℕ} (hk : 0 < k) : (eqSizes N k).length = k := by
  rw [eqSizes, List.length_append, List.length_replicate, List.length_replicate]
  have := (Nat.mod_lt N hk).le
  omega

theorem mem_eqSizes {N k c : ℕ} (hc : c ∈ eqSizes N k) : c = N / k ∨ c = N / k + 1 := by
  rw [eqSizes, List.mem_append] at hc
  rcases hc with hc | hc
  · exact Or.inl (List.eq_of_mem_replicate hc)
  · exact Or.inr (List.eq_of_mem_replicate hc)

theorem eqSizes_pairwise (N k : ℕ) : (eqSizes N k).Pairwise (· ≤ ·) := by
  rw [eqSizes, List.pairwise_append]
  refine ⟨List.pairwise_replicate.2 (Or.inr le_rfl), List.pairwise_replicate.2 (Or.inr le_rfl),
    fun a ha b hb => ?_⟩
  rw [List.eq_of_mem_replicate ha, List.eq_of_mem_replicate hb]
  omega

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **An equitable split with proportional degrees.** If `k ≤ |A|` and `|S|` is small compared with
`(θ² ⌊|A|/k⌋)²`, then `A` splits into parts of the equitable sizes `eqSizes |A| k` in which every
vertex `v ∈ S` has `d(v, A)·|Q|/|A|` neighbours up to `θ|A|`. -/
theorem exists_degree_split (G : SimpleGraph W) [DecidableRel G.Adj] (A S : Finset W) {k : ℕ}
    (hk : 0 < k) (hkA : k ≤ #A) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hroom : 2 * ((#S * 2 : ℕ) : ℝ) < (θ ^ 2 * ((#A / k : ℕ) : ℝ) / 32) ^ 2) :
    ∃ Ps : List (Finset W), List.Forall₂ (fun Q c => Q.card = c) Ps (eqSizes #A k) ∧
      (∀ Q ∈ Ps, Q ⊆ A) ∧ (∀ a ∈ A, ∃ Q ∈ Ps, a ∈ Q) ∧ Ps.Pairwise (fun Q Q' => Disjoint Q Q') ∧
      ∀ Q ∈ Ps, ∀ v ∈ S, |(#(Q.filter (G.Adj v)) : ℝ) - #(A.filter (G.Adj v)) * #Q / #A| ≤
        θ * #A := by
  classical
  have hA0 : 0 < #A := hk.trans_le hkA
  have hAR : (0 : ℝ) < #A := by exact_mod_cast hA0
  have hq : 0 < #A / k := Nat.div_pos hkA hk
  let I : Finset (W × Bool) := S ×ˢ univ
  let T : W × Bool → Finset W := fun p =>
    if p.2 then A.filter (G.Adj p.1) else A.filter fun w => ¬ G.Adj p.1 w
  have hTA : ∀ p, T p ⊆ A := fun p => by
    by_cases h : p.2 <;> simp only [T, h, ite_true, ite_false, Bool.false_eq_true] <;>
      exact filter_subset _ _
  have hI : (I.card : ℝ) = ((#S * 2 : ℕ) : ℝ) := by
    simp [I, card_product]
  obtain ⟨Ps, hsz, hsub, hcov, hdisj, hbd⟩ := BKLO.exists_balanced_parts (I := I) T hA0 θ hθ0 hθ1
    (eqSizes #A k) A 0 le_rfl (eqSizes_sum _ hk).symm (eqSizes_pairwise _ _)
    (fun c hc => by
      rcases mem_eqSizes hc with rfl | rfl
      · exact hq
      · omega)
    (fun c hc => by
      rw [hI]
      refine hroom.trans_le ?_
      have hqc : ((#A / k : ℕ) : ℝ) ≤ (c : ℝ) := by
        rcases mem_eqSizes hc with rfl | rfl
        · exact le_rfl
        · exact_mod_cast Nat.le_succ _
      gcongr)
    (fun p _ => by
      rw [inter_eq_left.2 (hTA p), mul_div_assoc, div_self hAR.ne', mul_one, add_zero])
  refine ⟨Ps, hsz, hsub, hcov, hdisj, fun Q hQ v hv => ?_⟩
  have hQA := hsub Q hQ
  have key : ∀ b : Bool, T (v, b) ∩ Q = Q.filter fun w => (if b then G.Adj v w else ¬ G.Adj v w) := by
    intro b
    ext w
    cases b <;> simp only [T, mem_inter, mem_filter, ite_true, ite_false, Bool.false_eq_true] <;>
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hQA h.1, h.2⟩, h.1⟩⟩
  have h1 := hbd Q hQ (v, true) (mem_product.2 ⟨hv, mem_univ _⟩)
  have h2 := hbd Q hQ (v, false) (mem_product.2 ⟨hv, mem_univ _⟩)
  rw [key] at h1 h2
  simp only [ite_true, ite_false, Bool.false_eq_true, T, add_zero] at h1 h2
  have hsplitQ := card_filter_add_card_filter_not (s := Q) (fun w => G.Adj v w)
  have hsplitA := card_filter_add_card_filter_not (s := A) (fun w => G.Adj v w)
  have hQR : ((#(Q.filter (G.Adj v)) : ℕ) : ℝ) + ((#(Q.filter fun w => ¬ G.Adj v w) : ℕ) : ℝ) =
      (#Q : ℝ) := by exact_mod_cast hsplitQ
  have hAR' : ((#(A.filter (G.Adj v)) : ℕ) : ℝ) + ((#(A.filter fun w => ¬ G.Adj v w) : ℕ) : ℝ) =
      (#A : ℝ) := by exact_mod_cast hsplitA
  have hexp : ((#(A.filter fun w => ¬ G.Adj v w) : ℕ) : ℝ) * #Q / #A =
      #Q - ((#(A.filter (G.Adj v)) : ℕ) : ℝ) * #Q / #A := by
    rw [← hAR'] at hAR ⊢
    field_simp
    ring
  rw [abs_le]
  constructor <;> nlinarith [h1, h2, hQR, hexp]

/-- The vertices of `U` in class `j`. -/
def cls (part : W → Fin 3) (U : Finset W) (j : Fin 3) : Finset W := U.filter fun w => part w = j

theorem cls_subset (part : W → Fin 3) (U : Finset W) (j : Fin 3) : cls part U j ⊆ U :=
  filter_subset _ _

theorem part_of_mem_cls {part : W → Fin 3} {U : Finset W} {j : Fin 3} {w : W}
    (h : w ∈ cls part U j) : part w = j := (mem_filter.1 h).2

/-- **Proposition 7.1 for tripartite graphs, one level.** A set `U` with `N` vertices in each class
splits into `k` parts, each with the same number `(eqSizes N k)[i]` of vertices in every class, in
which every vertex `v ∈ U` has in each class its proportional share of neighbours up to `θN`. -/
theorem exists_kpartition (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    (U : Finset W) {N k : ℕ} (hU : ∀ j, #(cls part U j) = N) (hk : 0 < k) (hkN : k ≤ N)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hroom : 2 * ((#U * 2 : ℕ) : ℝ) < (θ ^ 2 * ((N / k : ℕ) : ℝ) / 32) ^ 2) :
    ∃ P : ℕ → Finset W,
      (∀ i < k, P i ⊆ U) ∧ (∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) ∧
      (∀ a ∈ U, ∃ i < k, a ∈ P i) ∧
      (∀ i < k, ∀ j, #(cls part (P i) j) = (eqSizes N k).getD i 0) ∧
      ∀ i < k, ∀ j, ∀ v ∈ U, |(#((cls part (P i) j).filter (G.Adj v)) : ℝ) -
        #((cls part U j).filter (G.Adj v)) * #(cls part (P i) j) / N| ≤ θ * N := by
  classical
  have key : ∀ j : Fin 3, ∃ Ps : List (Finset W),
      List.Forall₂ (fun Q c => Q.card = c) Ps (eqSizes N k) ∧
      (∀ Q ∈ Ps, Q ⊆ cls part U j) ∧ (∀ a ∈ cls part U j, ∃ Q ∈ Ps, a ∈ Q) ∧
      Ps.Pairwise (fun Q Q' => Disjoint Q Q') ∧
      ∀ Q ∈ Ps, ∀ v ∈ U, |(#(Q.filter (G.Adj v)) : ℝ) -
        #((cls part U j).filter (G.Adj v)) * #Q / N| ≤ θ * N := by
    intro j
    have h := exists_degree_split G (cls part U j) U hk (by rw [hU j]; exact hkN) hθ0 hθ1
      (by rw [hU j]; exact hroom)
    rw [hU j] at h
    exact h
  choose Ps hsz hsub hcov hdisj hdeg using key
  have hlen : ∀ j, (Ps j).length = k := fun j => by
    rw [(hsz j).length_eq, eqSizes_length N hk]
  let P : ℕ → Finset W := fun i => univ.biUnion fun j => (Ps j).getD i ∅
  have hget : ∀ j, ∀ i < k, (Ps j).getD i ∅ ∈ Ps j := fun j i hi => by
    rw [List.getD_eq_getElem _ _ (by rw [hlen j]; exact hi)]
    exact List.getElem_mem _
  have hclsP : ∀ i < k, ∀ j, cls part (P i) j = (Ps j).getD i ∅ := by
    intro i hi j
    ext w
    simp only [cls, P, mem_filter, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨⟨j', hw⟩, hwj⟩
      have := part_of_mem_cls (hsub j' _ (hget j' i hi) hw)
      rw [this] at hwj
      rwa [← hwj]
    · intro hw
      exact ⟨⟨j, hw⟩, part_of_mem_cls (hsub j _ (hget j i hi) hw)⟩
  refine ⟨P, fun i hi => ?_, fun i hi i' hi' hne => ?_, fun a ha => ?_, fun i hi j => ?_,
    fun i hi j v hv => ?_⟩
  · intro w hw
    obtain ⟨j, -, hw⟩ := mem_biUnion.1 hw
    exact cls_subset part U j (hsub j _ (hget j i hi) hw)
  · refine disjoint_left.2 fun w hw hw' => ?_
    obtain ⟨j, -, hw⟩ := mem_biUnion.1 hw
    obtain ⟨j', -, hw'⟩ := mem_biUnion.1 hw'
    have h1 := part_of_mem_cls (hsub j _ (hget j i hi) hw)
    have h2 := part_of_mem_cls (hsub j' _ (hget j' i' hi') hw')
    rw [h1] at h2
    subst h2
    rw [List.getD_eq_getElem _ _ (by rw [hlen j]; exact hi)] at hw
    rw [List.getD_eq_getElem _ _ (by rw [hlen j]; exact hi')] at hw'
    have hpw := List.pairwise_iff_getElem.1 (hdisj j)
    rcases lt_or_gt_of_ne hne with h | h
    · exact disjoint_left.1 (hpw i i' _ _ h) hw hw'
    · exact disjoint_left.1 (hpw i' i _ _ h) hw' hw
  · have haj : a ∈ cls part U (part a) := mem_filter.2 ⟨ha, rfl⟩
    obtain ⟨Q, hQ, haQ⟩ := hcov _ a haj
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hQ
    have hik : i < k := hlen (part a) ▸ hi
    refine ⟨i, hik, mem_biUnion.2 ⟨part a, mem_univ _, ?_⟩⟩
    rwa [List.getD_eq_getElem _ _ hi]
  · rw [hclsP i hi j]
    have hik : i < (Ps j).length := by rw [hlen j]; exact hi
    have hik' : i < (eqSizes N k).length := by rw [eqSizes_length N hk]; exact hi
    rw [List.getD_eq_getElem _ _ hik, List.getD_eq_getElem _ _ hik']
    have := (hsz j).get hik hik'
    simpa using this
  · rw [hclsP i hi j]
    exact hdeg j _ (hget j i hi) v hv

end BKLOT
