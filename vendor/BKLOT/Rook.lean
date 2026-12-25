/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Embedding

/-!
# A deterministic auxiliary graph for degree balancing

Lemma 10.9 of BKLOT needs a graph `R` on a cell `C` with small maximum degree in which every two
vertices have many common neighbours; the paper takes a random graph. We use a rook graph instead:
enumerate `C`, put the vertex with index `i` in row `i mod q` and column `⌊i/q⌋ mod q`, and join two
vertices of `C` sharing a row or a column. Every row-column block has at least `⌊|C|/q²⌋` vertices,
so any two vertices `s₁, s₂` have that many common neighbours (the block of the row of `s₁` and the
column of `s₂`), while every vertex has at most `2(|C|/q + q)` neighbours.

For the embedding lemma, `rookG C q` also joins every pair leaving `C`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The index of a vertex in an enumeration of `C`. -/
noncomputable def rIdx (C : Finset W) (x : W) : ℕ :=
  if h : x ∈ C then (C.equivFin ⟨x, h⟩).val else 0

theorem rIdx_lt {C : Finset W} {x : W} (hx : x ∈ C) : rIdx C x < #C := by
  rw [rIdx, dif_pos hx]
  exact (C.equivFin ⟨x, hx⟩).isLt

theorem rIdx_inj {C : Finset W} {x y : W} (hx : x ∈ C) (hy : y ∈ C) (h : rIdx C x = rIdx C y) :
    x = y := by
  rw [rIdx, rIdx, dif_pos hx, dif_pos hy] at h
  have := C.equivFin.injective (Fin.ext h)
  exact congrArg Subtype.val this

theorem exists_rIdx {C : Finset W} {i : ℕ} (hi : i < #C) : ∃ x ∈ C, rIdx C x = i := by
  refine ⟨(C.equivFin.symm ⟨i, hi⟩).val, (C.equivFin.symm ⟨i, hi⟩).property, ?_⟩
  rw [rIdx, dif_pos (C.equivFin.symm ⟨i, hi⟩).property]
  simp

/-- The row of a vertex. -/
noncomputable def rRow (C : Finset W) (q : ℕ) (x : W) : ℕ := rIdx C x % q

/-- The column of a vertex. -/
noncomputable def rCol (C : Finset W) (q : ℕ) (x : W) : ℕ := rIdx C x / q % q

/-- The rook graph on `C`, with all pairs leaving `C`. -/
noncomputable def rookG (C : Finset W) (q : ℕ) : SimpleGraph W where
  Adj x y := x ≠ y ∧ (x ∉ C ∨ y ∉ C ∨ rRow C q x = rRow C q y ∨ rCol C q x = rCol C q y)
  symm := ⟨fun x y h => ⟨h.1.symm, by
    rcases h.2 with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inl h.symm))
    · exact Or.inr (Or.inr (Or.inr h.symm))⟩⟩
  loopless := ⟨fun x h => h.1 rfl⟩

noncomputable instance (C : Finset W) (q : ℕ) : DecidableRel (rookG C q).Adj :=
  Classical.decRel _

/-- The vertices of `C` with indices in a set. -/
theorem card_filter_rIdx (C : Finset W) (p : ℕ → Prop) [DecidablePred p] :
    #(C.filter fun x => p (rIdx C x)) = #((range #C).filter p) := by
  refine card_bij (fun x _ => rIdx C x) (fun x hx => ?_) (fun x hx y hy h => ?_) (fun i hi => ?_)
  · obtain ⟨hx, hp⟩ := mem_filter.1 hx
    exact mem_filter.2 ⟨mem_range.2 (rIdx_lt hx), hp⟩
  · exact rIdx_inj (mem_filter.1 hx).1 (mem_filter.1 hy).1 h
  · obtain ⟨hi, hp⟩ := mem_filter.1 hi
    obtain ⟨x, hx, rfl⟩ := exists_rIdx (mem_range.1 hi)
    exact ⟨x, mem_filter.2 ⟨hx, hp⟩, rfl⟩

/-- Every row-column block has at least `⌊|C|/q²⌋` vertices. -/
theorem card_block {C : Finset W} {q r c : ℕ} (hr : r < q) (hc : c < q) :
    #C / q ^ 2 ≤ #(C.filter fun x => rRow C q x = r ∧ rCol C q x = c) := by
  have hq : 0 < q := by omega
  unfold rRow rCol
  rw [card_filter_rIdx C (fun i => i % q = r ∧ i / q % q = c)]
  calc #C / q ^ 2 = #((range (#C / q ^ 2)).image fun s => r + q * (c + q * s)) := by
        rw [card_image_of_injective _ fun s s' h => by
          try simp only at h
          have h1 : q * (c + q * s) = q * (c + q * s') := by omega
          have h2 := Nat.eq_of_mul_eq_mul_left hq h1
          have h3 : q * s = q * s' := by omega
          exact Nat.eq_of_mul_eq_mul_left hq h3, card_range]
    _ ≤ _ := by
        refine card_le_card fun i hi => ?_
        obtain ⟨s, hs, rfl⟩ := mem_image.1 hi
        have hs := mem_range.1 hs
        refine mem_filter.2 ⟨mem_range.2 ?_, ?_, ?_⟩
        · have h1 : (s + 1) * q ^ 2 ≤ #C := by
            have := Nat.div_mul_le_self #C (q ^ 2)
            have h4 : (s + 1) * q ^ 2 ≤ #C / q ^ 2 * q ^ 2 := Nat.mul_le_mul_right _ hs
            omega
          have h2 : r + q * c < q * q := by
            have : q * c ≤ q * (q - 1) := Nat.mul_le_mul_left _ (by omega)
            have : q * (q - 1) + q = q * q := by
              rw [← Nat.mul_succ]; congr 1; omega
            omega
          have : r + q * (c + q * s) = r + q * c + q * q * s := by ring
          rw [this]
          nlinarith
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        · rw [Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt hr, Nat.zero_add,
            Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hc]

/-- Any at most two vertices have at least `⌊|C|/q²⌋ - 2` common neighbours in `C`. -/
theorem card_common_rook {C : Finset W} {q : ℕ} (hq : 0 < q) (S : Finset W) (hS : #S ≤ 2) :
    #C / q ^ 2 - 2 ≤ #(commonNbrs (rookG C q) S ∩ C) := by
  classical
  obtain ⟨r, c, hr, hc, hrc⟩ : ∃ r c, r < q ∧ c < q ∧
      ∀ s ∈ S ∩ C, rRow C q s = r ∨ rCol C q s = c := by
    rcases (S ∩ C).eq_empty_or_nonempty with h | ⟨s₁, hs₁⟩
    · exact ⟨0, 0, hq, hq, by simp [h]⟩
    · rcases ((S ∩ C).erase s₁).eq_empty_or_nonempty with h' | ⟨s₂, hs₂⟩
      · refine ⟨rRow C q s₁, 0, Nat.mod_lt _ hq, hq, fun s hs => Or.inl ?_⟩
        by_contra hne
        have : s ∈ (S ∩ C).erase s₁ := mem_erase.2 ⟨fun h => hne (h ▸ rfl), hs⟩
        rw [h'] at this
        exact absurd this (notMem_empty _)
      · refine ⟨rRow C q s₁, rCol C q s₂, Nat.mod_lt _ hq, Nat.mod_lt _ hq, fun s hs => ?_⟩
        by_contra hcon
        push Not at hcon
        have hs1 : s ≠ s₁ := fun h => hcon.1 (h ▸ rfl)
        have hs2 : s ≠ s₂ := fun h => hcon.2 (h ▸ rfl)
        obtain ⟨hs₂1, hs₂S⟩ := mem_erase.1 hs₂
        have hsub : ({s₁, s₂, s} : Finset W) ⊆ S ∩ C := by
          intro z hz
          simp only [mem_insert, mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact hs₁
          · exact hs₂S
          · exact hs
        have h3 : #({s₁, s₂, s} : Finset W) = 3 := by
          rw [card_insert_of_notMem (by simp [Ne.symm hs₂1, Ne.symm hs1]),
            card_insert_of_notMem (by simp [Ne.symm hs2]), card_singleton]
        have := card_le_card hsub
        have := card_le_card (inter_subset_left : S ∩ C ⊆ S)
        omega
  set B := C.filter fun x => rRow C q x = r ∧ rCol C q x = c
  have hB : #C / q ^ 2 ≤ #B := card_block hr hc
  have hsub : B \ S ⊆ commonNbrs (rookG C q) S ∩ C := by
    intro w hw
    obtain ⟨hwB, hwS⟩ := mem_sdiff.1 hw
    obtain ⟨hwC, hwr, hwc⟩ := mem_filter.1 hwB
    refine mem_inter.2 ⟨?_, hwC⟩
    simp only [commonNbrs, mem_filter, mem_univ, true_and]
    intro s hs
    refine ⟨fun h => hwS (h ▸ hs), ?_⟩
    by_cases hsC : s ∈ C
    · rcases hrc s (mem_inter.2 ⟨hs, hsC⟩) with h | h
      · exact Or.inr (Or.inr (Or.inl (h.trans hwr.symm)))
      · exact Or.inr (Or.inr (Or.inr (h.trans hwc.symm)))
    · exact Or.inl hsC
  have := card_le_card hsub
  have := le_card_sdiff S B
  omega

/-- The number of vertices of `C` in a row is at most `|C|/q + 1`. -/
theorem card_row {C : Finset W} {q : ℕ} (hq : 0 < q) (r : ℕ) :
    #(C.filter fun x => rRow C q x = r) ≤ #C / q + 1 := by
  unfold rRow
  rw [card_filter_rIdx C (fun i => i % q = r)]
  calc #((range #C).filter fun i => i % q = r)
      ≤ #((range (#C / q + 1)).image fun s => r + q * s) := by
        refine card_le_card fun i hi => ?_
        obtain ⟨hi, hir⟩ := mem_filter.1 hi
        refine mem_image.2 ⟨i / q, mem_range.2 ?_, ?_⟩
        · have := Nat.div_le_div_right (c := q) (mem_range.1 hi).le
          omega
        · have := Nat.mod_add_div i q
          omega
    _ ≤ #C / q + 1 := card_image_le.trans (card_range _).le

/-- The number of vertices of `C` in a column is at most `|C|/q + q`. -/
theorem card_col {C : Finset W} {q : ℕ} (hq : 0 < q) (c : ℕ) :
    #(C.filter fun x => rCol C q x = c) ≤ #C / q + q := by
  unfold rCol
  rw [card_filter_rIdx C (fun i => i / q % q = c)]
  calc #((range #C).filter fun i => i / q % q = c)
      ≤ #(((range q) ×ˢ (range (#C / q / q + 1))).image fun p => p.1 + q * (c + q * p.2)) := by
        refine card_le_card fun i hi => ?_
        obtain ⟨hi, hic⟩ := mem_filter.1 hi
        refine mem_image.2 ⟨(i % q, i / q / q), mem_product.2 ⟨mem_range.2 (Nat.mod_lt _ hq),
          mem_range.2 ?_⟩, ?_⟩
        · have h1 := Nat.div_le_div_right (c := q) (mem_range.1 hi).le
          have h2 := Nat.div_le_div_right (c := q) h1
          omega
        · have h1 := Nat.mod_add_div i q
          have h2 := Nat.mod_add_div (i / q) q
          simp only
          rw [hic] at h2
          rw [← h2] at h1
          linarith
    _ ≤ q * (#C / q / q + 1) := card_image_le.trans (by rw [card_product, card_range, card_range])
    _ ≤ #C / q + q := by
        have := Nat.div_mul_le_self (#C / q) q
        nlinarith [Nat.mul_comm q (#C / q / q)]

end BKLOT
