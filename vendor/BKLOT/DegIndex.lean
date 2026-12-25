/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegSpecs

/-!
# Indexing the degree transfer gadgets, and their root counts

The gadgets `specs part P k q` are numbered `0, …, m - 1`. Every vertex `w` is the first root of
at most `k (2(c/q) + q + 1)` gadgets (the other part and the second root determine the gadget), and
likewise the second root; so there are at most `|W| k (2(c/q) + q + 1)` gadgets.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Theta

/-- A gadget tuple as gadget data. -/
def toD (t : ℕ × ℕ × Fin 3 × W × W) : DSpec W := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2⟩

/-- The `i`-th element of a finite set of tuples. -/
noncomputable def tAt (T : Finset (ℕ × ℕ × Fin 3 × W × W)) (t₀ : ℕ × ℕ × Fin 3 × W × W)
    (i : ℕ) : ℕ × ℕ × Fin 3 × W × W :=
  if h : i < #T then (T.equivFin.symm ⟨i, h⟩).val else t₀

/-- The index of a tuple. -/
noncomputable def tIdx (T : Finset (ℕ × ℕ × Fin 3 × W × W)) (t : ℕ × ℕ × Fin 3 × W × W) : ℕ :=
  if h : t ∈ T then (T.equivFin ⟨t, h⟩).val else 0

variable {T : Finset (ℕ × ℕ × Fin 3 × W × W)} {t₀ : ℕ × ℕ × Fin 3 × W × W}

theorem tAt_mem {i : ℕ} (hi : i < #T) : tAt T t₀ i ∈ T := by
  rw [tAt, dif_pos hi]
  exact (T.equivFin.symm ⟨i, hi⟩).property

theorem tIdx_lt {t : ℕ × ℕ × Fin 3 × W × W} (ht : t ∈ T) : tIdx T t < #T := by
  rw [tIdx, dif_pos ht]
  exact (T.equivFin ⟨t, ht⟩).isLt

theorem tAt_tIdx {t : ℕ × ℕ × Fin 3 × W × W} (ht : t ∈ T) : tAt T t₀ (tIdx T t) = t := by
  rw [tAt, dif_pos (tIdx_lt ht)]
  simp [tIdx, ht]

theorem tIdx_tAt {i : ℕ} (hi : i < #T) : tIdx T (tAt T t₀ i) = i := by
  rw [tIdx, dif_pos (tAt_mem hi)]
  simp [tAt, hi]

theorem tIdx_inj {t t' : ℕ × ℕ × Fin 3 × W × W} (ht : t ∈ T) (ht' : t' ∈ T)
    (h : tIdx T t = tIdx T t') : t = t' := by
  rw [← tAt_tIdx (t₀ := t) ht, ← tAt_tIdx (t₀ := t) ht', h]

/-- Counting indices by their tuples. -/
theorem card_filter_tAt (p : ℕ × ℕ × Fin 3 × W × W → Prop) [DecidablePred p] :
    #((range #T).filter fun i => p (tAt T t₀ i)) = #(T.filter p) := by
  refine card_bij (fun i _ => tAt T t₀ i) (fun i hi => ?_) (fun i hi i' hi' h => ?_)
    (fun t ht => ?_)
  · obtain ⟨hi, hp⟩ := mem_filter.1 hi
    exact mem_filter.2 ⟨tAt_mem (mem_range.1 hi), hp⟩
  · rw [← tIdx_tAt (t₀ := t₀) (mem_range.1 (mem_filter.1 hi).1),
      ← tIdx_tAt (t₀ := t₀) (mem_range.1 (mem_filter.1 hi').1), h]
  · obtain ⟨ht, hp⟩ := mem_filter.1 ht
    exact ⟨tIdx T t, mem_filter.2 ⟨mem_range.2 (tIdx_lt ht), by rw [tAt_tIdx ht]; exact hp⟩,
      tAt_tIdx ht⟩

end Theta

open Theta

/-- The gadgets with a given first root. -/
theorem card_specs_x {part : W → Fin 3} {P : ℕ → Finset W} {k q cm : ℕ} (hq : 0 < q)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hcm : ∀ a < k, ∀ j : Fin 3, #(cls part (P a) j) ≤ cm) (w : W) :
    #((specs part P k q).filter fun t => t.2.2.2.1 = w) ≤ k * (2 * (cm / q) + q + 1) := by
  classical
  rcases ((specs part P k q).filter fun t => t.2.2.2.1 = w).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · rw [h]; exact Nat.zero_le _
  obtain ⟨ht₀, hw₀⟩ := mem_filter.1 ht₀
  obtain ⟨h01, h0k, hw0C⟩ := mem_specs.1 ht₀
  -- all these gadgets have the part and class of `w`
  have hpart : ∀ t ∈ (specs part P k q).filter (fun t => t.2.2.2.1 = w),
      t.1 = t₀.1 ∧ t.2.2.1 = t₀.2.2.1 := by
    intro t ht
    obtain ⟨ht, hw⟩ := mem_filter.1 ht
    obtain ⟨h1, hk, hC⟩ := mem_specs.1 ht
    have hw0C' := hw0C.1
    have hC' := hC.1
    rw [hw] at hC'
    rw [hw₀] at hw0C'
    refine ⟨?_, (part_of_mem_cls hC').symm.trans (part_of_mem_cls hw0C')⟩
    by_contra hne
    exact disjoint_left.1 (hdisjP t.1 (by omega) t₀.1 (by omega) hne) (cls_subset _ _ _ hC')
      (cls_subset _ _ _ hw0C')
  calc #((specs part P k q).filter fun t => t.2.2.2.1 = w)
      ≤ #(range k ×ˢ (univ.filter fun z => rookAdj (cls part (P t₀.1) t₀.2.2.1) q w z)) := by
        refine card_le_card_of_injOn (fun t => (t.2.1, t.2.2.2.2)) (fun t ht => ?_)
          (fun t ht t' ht' h => ?_)
        · have ht := mem_coe.1 ht
          obtain ⟨h1, h2⟩ := hpart t ht
          obtain ⟨ht', hw⟩ := mem_filter.1 ht
          obtain ⟨-, hk, hadj⟩ := mem_specs.1 ht'
          rw [h1, h2, hw] at hadj
          exact mem_product.2 ⟨mem_range.2 hk, mem_filter.2 ⟨mem_univ _, hadj⟩⟩
        · have ht := mem_coe.1 ht
          have ht' := mem_coe.1 ht'
          obtain ⟨h1, h2⟩ := hpart t ht
          obtain ⟨h1', h2'⟩ := hpart t' ht'
          have hw := (mem_filter.1 ht).2
          have hw' := (mem_filter.1 ht').2
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (h1.trans h1'.symm) (Prod.ext h.1 (Prod.ext (h2.trans h2'.symm)
            (Prod.ext (hw.trans hw'.symm) h.2)))
    _ ≤ k * (2 * (cm / q) + q + 1) := by
        rw [card_product, card_range]
        exact Nat.mul_le_mul_left _ (card_rook_nbrs hq w (hcm _ (by omega) _))

/-- The gadgets with a given second root. -/
theorem card_specs_z {part : W → Fin 3} {P : ℕ → Finset W} {k q cm : ℕ} (hq : 0 < q)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hcm : ∀ a < k, ∀ j : Fin 3, #(cls part (P a) j) ≤ cm) (w : W) :
    #((specs part P k q).filter fun t => t.2.2.2.2 = w) ≤ k * (2 * (cm / q) + q + 1) := by
  classical
  rcases ((specs part P k q).filter fun t => t.2.2.2.2 = w).eq_empty_or_nonempty with h | ⟨t₀, ht₀⟩
  · rw [h]; exact Nat.zero_le _
  obtain ⟨ht₀, hw₀⟩ := mem_filter.1 ht₀
  obtain ⟨h01, h0k, hw0C⟩ := mem_specs.1 ht₀
  have hpart : ∀ t ∈ (specs part P k q).filter (fun t => t.2.2.2.2 = w),
      t.1 = t₀.1 ∧ t.2.2.1 = t₀.2.2.1 := by
    intro t ht
    obtain ⟨ht, hw⟩ := mem_filter.1 ht
    obtain ⟨h1, hk, hC⟩ := mem_specs.1 ht
    have hC' := hC.2.1
    have hw0C' := hw0C.2.1
    rw [hw] at hC'
    rw [hw₀] at hw0C'
    refine ⟨?_, (part_of_mem_cls hC').symm.trans (part_of_mem_cls hw0C')⟩
    by_contra hne
    exact disjoint_left.1 (hdisjP t.1 (by omega) t₀.1 (by omega) hne) (cls_subset _ _ _ hC')
      (cls_subset _ _ _ hw0C')
  have hsymm : ∀ (C : Finset W) x z, rookAdj C q x z → rookAdj C q z x := by
    rintro C x z ⟨hx, hz, hne, h | h⟩
    · exact ⟨hz, hx, Ne.symm hne, Or.inl h.symm⟩
    · exact ⟨hz, hx, Ne.symm hne, Or.inr h.symm⟩
  calc #((specs part P k q).filter fun t => t.2.2.2.2 = w)
      ≤ #(range k ×ˢ (univ.filter fun z => rookAdj (cls part (P t₀.1) t₀.2.2.1) q w z)) := by
        refine card_le_card_of_injOn (fun t => (t.2.1, t.2.2.2.1)) (fun t ht => ?_)
          (fun t ht t' ht' h => ?_)
        · have ht := mem_coe.1 ht
          obtain ⟨h1, h2⟩ := hpart t ht
          obtain ⟨ht', hw⟩ := mem_filter.1 ht
          obtain ⟨-, hk, hadj⟩ := mem_specs.1 ht'
          rw [h1, h2, hw] at hadj
          exact mem_product.2 ⟨mem_range.2 hk, mem_filter.2 ⟨mem_univ _, hsymm _ _ _ hadj⟩⟩
        · have ht := mem_coe.1 ht
          have ht' := mem_coe.1 ht'
          obtain ⟨h1, h2⟩ := hpart t ht
          obtain ⟨h1', h2'⟩ := hpart t' ht'
          have hw := (mem_filter.1 ht).2
          have hw' := (mem_filter.1 ht').2
          simp only [Prod.mk.injEq] at h
          exact Prod.ext (h1.trans h1'.symm) (Prod.ext h.1 (Prod.ext (h2.trans h2'.symm)
            (Prod.ext h.2 (hw.trans hw'.symm))))
    _ ≤ k * (2 * (cm / q) + q + 1) := by
        rw [card_product, card_range]
        exact Nat.mul_le_mul_left _ (card_rook_nbrs hq w (hcm _ (by omega) _))

/-- The number of gadgets. -/
theorem card_specs {part : W → Fin 3} {P : ℕ → Finset W} {k q cm : ℕ} (hq : 0 < q)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hcm : ∀ a < k, ∀ j : Fin 3, #(cls part (P a) j) ≤ cm) :
    #(specs part P k q) ≤ Fintype.card W * (k * (2 * (cm / q) + q + 1)) := by
  classical
  rw [card_eq_sum_card_fiberwise (f := fun t => t.2.2.2.1) (t := univ) fun _ _ => mem_univ _]
  calc ∑ w, #((specs part P k q).filter fun t => t.2.2.2.1 = w)
      ≤ ∑ _w : W, k * (2 * (cm / q) + q + 1) :=
        sum_le_sum fun w _ => card_specs_x hq hdisjP hcm w
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul]

end BKLOT
