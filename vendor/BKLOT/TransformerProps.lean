/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.TransformerValid

/-!
# Properties of the concrete transformer used for embedding it

For a valid input, the transformer `T = I.toTData.T I.H`

* is edge-disjoint from `H` and from `φ(H)`, and every edge of `T` has a fresh end (`≥ b`);
* has back-degeneracy at most `4`: the smaller neighbours of `z e` lie in `e ∪ φ(e)`, and those of
  a vertex of `S x` are among `x`, `φ x` and its partners in `M₁ x` and `M₂ x`.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace TInput

variable {I : TInput} (hI : I.Valid)
include hI

theorem mem_T {f : Sym2 ℕ} : f ∈ I.toTData.T I.H ↔
    (∃ x ∈ supp I.H, ∃ e ∈ I.H, x ∈ e ∧ f = s(x, zv I.b e)) ∨
    (∃ x ∈ supp I.H, ∃ e ∈ I.H, x ∈ e ∧ f = s(I.φ x, zv I.b e)) ∨
    (∃ x ∈ supp I.H, ∃ w ∈ I.toTData.S x, f = s(x, w) ∨ f = s(I.φ x, w)) ∨
    (∃ x ∈ supp I.H, f ∈ I.M₁ x) ∨ (∃ x ∈ supp I.H, f ∈ I.M₂ x) := by
  simp only [TData.T, mem_union, mem_biUnion, mem_star, mem_Z_iff hI]
  constructor
  · rintro ((((⟨x, hx, u, ⟨e, he, hxe, rfl⟩, rfl⟩ | ⟨x, hx, u, ⟨e, he, hxe, rfl⟩, rfl⟩) |
      ⟨x, hx, (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)⟩) | ⟨x, hx, hf⟩) | ⟨x, hx, hf⟩)
    · exact Or.inl ⟨x, hx, e, he, hxe, rfl⟩
    · exact Or.inr (Or.inl ⟨x, hx, e, he, hxe, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx, w, hw, Or.inl rfl⟩))
    · exact Or.inr (Or.inr (Or.inl ⟨x, hx, w, hw, Or.inr rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨x, hx, hf⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨x, hx, hf⟩)))
  · rintro (⟨x, hx, e, he, hxe, rfl⟩ | ⟨x, hx, e, he, hxe, rfl⟩ |
      ⟨x, hx, w, hw, (rfl | rfl)⟩ | ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, _, ⟨e, he, hxe, rfl⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, _, ⟨e, he, hxe, rfl⟩, rfl⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨x, hx, Or.inl ⟨w, hw, rfl⟩⟩))
    · exact Or.inl (Or.inl (Or.inr ⟨x, hx, Or.inr ⟨w, hw, rfl⟩⟩))
    · exact Or.inl (Or.inr ⟨x, hx, hf⟩)
    · exact Or.inr ⟨x, hx, hf⟩

theorem zv_ge (e : Sym2 ℕ) : I.b ≤ zv I.b e := by unfold zv; omega

theorem S_ge {x w : ℕ} (hw : w ∈ I.toTData.S x) : I.b ≤ w := by
  obtain ⟨i, -, rfl⟩ := (mem_S hI).1 hw
  unfold sv; omega

theorem P_ge {x w : ℕ} (hw : w ∈ I.toTData.Z I.H x ∪ I.toTData.S x) : I.b ≤ w := by
  rcases mem_union.1 hw with hw | hw
  · obtain ⟨e, -, -, rfl⟩ := (mem_Z_iff hI).1 hw
    exact zv_ge hI e
  · exact S_ge hI hw

/-- Every edge of the transformer has an end `≥ b`, and every edge of a matching has both. -/
theorem T_fresh {f : Sym2 ℕ} (hf : f ∈ I.toTData.T I.H) : ∃ v ∈ f, I.b ≤ v := by
  rcases (mem_T hI).1 hf with ⟨x, -, e, -, -, rfl⟩ | ⟨x, -, e, -, -, rfl⟩ |
    ⟨x, -, w, hw, (rfl | rfl)⟩ | ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩
  · exact ⟨_, Sym2.mem_mk_right _ _, zv_ge hI e⟩
  · exact ⟨_, Sym2.mem_mk_right _ _, zv_ge hI e⟩
  · exact ⟨_, Sym2.mem_mk_right _ _, S_ge hI hw⟩
  · exact ⟨_, Sym2.mem_mk_right _ _, S_ge hI hw⟩
  · obtain ⟨v, hv, hvS⟩ := M₁_meets_S hI hx hf
    exact ⟨v, hv, S_ge hI hvS⟩
  · have := ((M₂_pm hI x).1 f hf)
    induction f using Sym2.ind with
    | _ p q => exact ⟨p, Sym2.mem_mk_left _ _, S_ge hI (this.2 p (Sym2.mem_mk_left _ _))⟩

theorem touches : Touches I.b (I.toTData.T I.H) := fun f hf => T_fresh hI hf

theorem H_lt {f : Sym2 ℕ} (hf : f ∈ I.H) {v : ℕ} (hv : v ∈ f) : v < I.b :=
  hI.lt_b v (mem_supp.2 ⟨f, hf, hv⟩)

theorem H'_lt {f : Sym2 ℕ} (hf : f ∈ I.toTData.H' I.H) {v : ℕ} (hv : v ∈ f) : v < I.b := by
  obtain ⟨e, he, rfl⟩ := mem_image.1 hf
  obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hv
  exact hI.φ_lt_b x (mem_supp.2 ⟨e, he, hx⟩)

theorem disjoint_T_H : Disjoint (I.toTData.T I.H) I.H := by
  refine disjoint_left.2 fun f hT hH => ?_
  obtain ⟨v, hv, hb⟩ := T_fresh hI hT
  exact absurd (H_lt hI hH hv) (not_lt.2 hb)

theorem disjoint_T_H' : Disjoint (I.toTData.T I.H) (I.toTData.H' I.H) := by
  refine disjoint_left.2 fun f hT hH => ?_
  obtain ⟨v, hv, hb⟩ := T_fresh hI hT
  exact absurd (H'_lt hI hH hv) (not_lt.2 hb)

end TInput

/-- The other ends of the edges of `M` at `v`. -/
def others (M : Finset (Sym2 ℕ)) (v : ℕ) : Finset ℕ :=
  (M.filter (v ∈ ·)).biUnion fun f => f.toFinset.erase v

theorem mem_others {M : Finset (Sym2 ℕ)} {v u : ℕ} :
    u ∈ others M v ↔ ∃ f ∈ M, v ∈ f ∧ u ∈ f ∧ u ≠ v := by
  simp only [others, mem_biUnion, mem_filter, mem_erase, Sym2.mem_toFinset]
  constructor
  · rintro ⟨f, ⟨hf, hv⟩, hne, hu⟩
    exact ⟨f, hf, hv, hu, hne⟩
  · rintro ⟨f, hf, hv, hu, hne⟩
    exact ⟨f, ⟨hf, hv⟩, hne, hu⟩

theorem card_others_le {M : Finset (Sym2 ℕ)} {P : Finset ℕ} (hM : IsPM M P) (v : ℕ) :
    #(others M v) ≤ 1 := by
  by_cases hv : v ∈ P
  · obtain ⟨f, ⟨hfM, hvf⟩, huniq⟩ := hM.2 v hv
    have : M.filter (v ∈ ·) = {f} := by
      ext g
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨hg, hvg⟩ => huniq g ⟨hg, hvg⟩, by rintro rfl; exact ⟨hfM, hvf⟩⟩
    rw [others, this, singleton_biUnion, card_erase_of_mem (Sym2.mem_toFinset.2 hvf),
      Sym2.card_toFinset_of_not_isDiag f (hM.1 f hfM).1]
  · have : M.filter (v ∈ ·) = ∅ :=
      filter_eq_empty_iff.2 fun f hf hvf => hv ((hM.1 f hf).2 v hvf)
    simp [others, this]

theorem card_toFinset_le_two (e : Sym2 ℕ) : #e.toFinset ≤ 2 := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [Sym2.toFinset_mk_eq]
    exact (card_insert_le _ _).trans (by simp)

namespace TInput

variable {I : TInput} (hI : I.Valid)
include hI

/-- The candidates for the smaller neighbours of `v` in the transformer. -/
noncomputable def backSet (I : TInput) (v : ℕ) : Finset ℕ :=
  (I.H.filter fun e => zv I.b e = v).biUnion (fun e => e.toFinset ∪ e.toFinset.image I.φ) ∪
    ((supp I.H).filter fun x => v ∈ I.toTData.S x).biUnion
      (fun x => {x, I.φ x} ∪ others (I.M₁ x) v ∪ others (I.M₂ x) v)

theorem card_backSet (v : ℕ) : #(I.backSet v) ≤ 4 := by
  have hV := toTData_valid hI
  have hB₂ : ∀ x, #({x, I.φ x} : Finset ℕ) ≤ 2 := fun x =>
    (card_insert_le _ _).trans (by simp)
  by_cases hA : ∃ e ∈ I.H, zv I.b e = v
  · obtain ⟨e, he, rfl⟩ := hA
    have h1 : (I.H.filter fun e' => zv I.b e' = zv I.b e) = {e} := by
      ext e'
      simp only [mem_filter, mem_singleton]
      exact ⟨fun ⟨_, h⟩ => zv_inj hI h, by rintro rfl; exact ⟨he, rfl⟩⟩
    have h2 : ((supp I.H).filter fun x => zv I.b e ∈ I.toTData.S x) = ∅ :=
      filter_eq_empty_iff.2 fun x hx h => hV.z_notMem_S e he x hx h
    rw [backSet, h1, h2, singleton_biUnion, biUnion_empty, union_empty]
    exact (card_union_le _ _).trans (add_le_add (card_toFinset_le_two e)
      (card_image_le.trans (card_toFinset_le_two e)))
  · have h1 : (I.H.filter fun e => zv I.b e = v) = ∅ :=
      filter_eq_empty_iff.2 fun e he h => hA ⟨e, he, h⟩
    by_cases hS : ∃ x ∈ supp I.H, v ∈ I.toTData.S x
    · obtain ⟨x, hx, hvx⟩ := hS
      have h2 : ((supp I.H).filter fun y => v ∈ I.toTData.S y) = {x} := by
        ext y
        simp only [mem_filter, mem_singleton]
        refine ⟨fun ⟨hy, hvy⟩ => ?_, by rintro rfl; exact ⟨hx, hvx⟩⟩
        by_contra hne
        exact disjoint_left.1 (hV.S_disj y hy x hx hne) hvy hvx
      rw [backSet, h1, h2, biUnion_empty, empty_union, singleton_biUnion]
      have ho₁ := card_others_le (M₁_pm hI hx) v
      have ho₂ := card_others_le (M₂_pm hI x) v
      calc #(({x, I.φ x} ∪ others (I.M₁ x) v) ∪ others (I.M₂ x) v)
          ≤ #({x, I.φ x} ∪ others (I.M₁ x) v) + #(others (I.M₂ x) v) := card_union_le _ _
        _ ≤ #({x, I.φ x} : Finset ℕ) + #(others (I.M₁ x) v) + #(others (I.M₂ x) v) :=
          add_le_add (card_union_le _ _) le_rfl
        _ ≤ 2 + 1 + 1 := add_le_add (add_le_add (hB₂ x) ho₁) ho₂
    · have h2 : ((supp I.H).filter fun y => v ∈ I.toTData.S y) = ∅ :=
        filter_eq_empty_iff.2 fun y hy h => hS ⟨y, hy, h⟩
      rw [backSet, h1, h2]
      simp

theorem backNbrs_subset (v : ℕ) : backNbrs (I.toTData.T I.H) v ⊆ I.backSet v := by
  have hV := toTData_valid hI
  intro u hu
  obtain ⟨huv, hT⟩ := mem_backNbrs.1 hu
  simp only [backSet, mem_union, mem_biUnion, mem_filter]
  rcases (mem_T hI).1 hT with ⟨x, hx, e, he, hxe, h⟩ | ⟨x, hx, e, he, hxe, h⟩ |
    ⟨x, hx, w, hw, (h | h)⟩ | ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩
  · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨e, ⟨he, h2.symm⟩, Or.inl (by rw [h1]; exact Sym2.mem_toFinset.2 hxe)⟩
    · rw [h1, h2] at huv
      exact absurd huv (not_lt.2 ((hI.lt_b x hx).le.trans (zv_ge hI e)))
  · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨e, ⟨he, h2.symm⟩, Or.inr (by
        rw [h1]; exact mem_image_of_mem _ (Sym2.mem_toFinset.2 hxe))⟩
    · rw [h1, h2] at huv
      exact absurd huv (not_lt.2 ((hI.φ_lt_b x hx).le.trans (zv_ge hI e)))
  · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨x, ⟨hx, h2 ▸ hw⟩, Or.inl (Or.inl (by rw [h1]; simp))⟩
    · rw [h1, h2] at huv
      exact absurd huv (not_lt.2 ((hI.lt_b x hx).le.trans (S_ge hI hw)))
  · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨x, ⟨hx, h2 ▸ hw⟩, Or.inl (Or.inl (by rw [h1]; simp))⟩
    · rw [h1, h2] at huv
      exact absurd huv (not_lt.2 ((hI.φ_lt_b x hx).le.trans (S_ge hI hw)))
  · have hvP := (M₁_pm hI hx).1 _ hf |>.2 v (Sym2.mem_mk_right _ _)
    rcases mem_union.1 hvP with hvZ | hvS
    · obtain ⟨e, he, -, hev⟩ := (mem_Z_iff hI).1 hvZ
      obtain ⟨w, hwf, hwS⟩ := M₁_meets_S hI hx hf
      rcases Sym2.mem_iff.1 hwf with hwu | hwv
      · rw [hwu] at hwS
        obtain ⟨i, -, hi⟩ := (mem_S hI).1 hwS
        rw [← hi, ← hev] at huv
        exact absurd huv (not_lt.2 (zv_lt_sv (pairCode_lt_of_mem hI he) x i).le)
      · rw [hwv, ← hev] at hwS
        exact absurd hwS (hV.z_notMem_S e he x hx)
    · exact Or.inr ⟨x, ⟨hx, hvS⟩, Or.inl (Or.inr (mem_others.2
        ⟨_, hf, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, huv.ne⟩))⟩
  · have hvS := (M₂_pm hI x).1 _ hf |>.2 v (Sym2.mem_mk_right _ _)
    exact Or.inr ⟨x, ⟨hx, hvS⟩, Or.inr (mem_others.2
      ⟨_, hf, Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _, huv.ne⟩)⟩

/-- **The transformer has back-degeneracy at most `4`.** -/
theorem natDegen_four : NatDegen 4 (I.toTData.T I.H) := fun v =>
  (card_le_card (backNbrs_subset hI v)).trans (card_backSet hI v)

end TInput

end BKLOT
