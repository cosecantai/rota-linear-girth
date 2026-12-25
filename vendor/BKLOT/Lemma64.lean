/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ExpansionI2

/-!
# Lemma 6.4 of Barber–Kühn–Lo–Osthus–Taylor, for triangles: a `(G, M_h)`-transformer

With `T₁` the transformer between `Gin` and `Gatt` (identification `φ₁`) and `T₂` the transformer
between `Gin` and `M_h` (identification `φ₂`, on fresh vertices above those of `T₁`), the edge set
`T_G = T₁ ∪ T₂ ∪ Gin ∪ Att` is a `(G, M_h)`-transformer:

* `T_G ∪ G = (T₁ ∪ Gatt) ∪ (T₂ ∪ Gin)`, and
* `T_G ∪ M_h = (T₁ ∪ Gin) ∪ (T₂ ∪ M_h) ∪ Att`,

all unions being edge-disjoint and every piece decomposing into triangles.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace TInput

variable {I : TInput} (hI : I.Valid)
include hI

/-- All vertices of the transformer lie below `b + 17 b²`. -/
theorem T_lt {f : Sym2 ℕ} (hf : f ∈ I.toTData.T I.H) {v : ℕ} (hv : v ∈ f) :
    v < I.b + 17 * I.b ^ 2 := by
  have hb : ∀ {w}, w < I.b → w < I.b + 17 * I.b ^ 2 := fun h => by nlinarith
  have hz : ∀ {e}, e ∈ I.H → zv I.b e < I.b + 17 * I.b ^ 2 := fun he => by
    have := pairCode_lt_of_mem hI he; unfold zv; nlinarith
  have hS : ∀ {x w}, x ∈ supp I.H → w ∈ I.toTData.S x → w < I.b + 17 * I.b ^ 2 := by
    intro x w hx hw
    obtain ⟨i, hi, rfl⟩ := (mem_S hI).1 hw
    have hxb := hI.lt_b x hx
    have hs : 2 * I.s = 4 * I.b := by unfold s; ring
    have : Nat.pair x i < (4 * I.b) ^ 2 := by
      refine (Nat.pair_lt_max_add_one_sq _ _).trans_le (Nat.pow_le_pow_left ?_ 2)
      have : max x i < 4 * I.b := max_lt (by omega) (by omega)
      omega
    unfold sv; nlinarith
  have hP : ∀ {x w}, x ∈ supp I.H → w ∈ I.toTData.Z I.H x ∪ I.toTData.S x →
      w < I.b + 17 * I.b ^ 2 := by
    intro x w hx hw
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨e, he, -, rfl⟩ := (mem_Z_iff hI).1 hw
      exact hz he
    · exact hS hx hw
  rcases (mem_T hI).1 hf with ⟨x, hx, e, he, hxe, rfl⟩ | ⟨x, hx, e, he, hxe, rfl⟩ |
    ⟨x, hx, w, hw, (rfl | rfl)⟩ | ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩ <;>
    (try rcases Sym2.mem_iff.1 hv with rfl | rfl)
  · exact hb (hI.lt_b _ hx)
  · exact hz he
  · exact hb (hI.φ_lt_b _ hx)
  · exact hz he
  · exact hb (hI.lt_b _ hx)
  · exact hS hx hw
  · exact hb (hI.φ_lt_b _ hx)
  · exact hS hx hw
  · exact hP hx ((M₁_pm hI hx).1 f hf |>.2 v hv)
  · exact hS hx ((M₂_pm hI x).1 f hf |>.2 v hv)

end TInput

namespace EInput

/-- The transformer between `Gin` and `Gatt`. -/
noncomputable def T₁ (J : EInput) : Finset (Sym2 ℕ) := J.I₁.toTData.T J.I₁.H

/-- The transformer between `Gin` and `M_h`. -/
noncomputable def T₂ (J : EInput) (M : MData) (idx : Sym2 ℕ → ℕ) : Finset (Sym2 ℕ) :=
  (J.I₂ M idx).toTData.T (J.I₂ M idx).H

/-- **The `(G, M_h)`-transformer of Lemma 6.4.** -/
noncomputable def TG (J : EInput) (M : MData) (idx : Sym2 ℕ → ℕ) : Finset (Sym2 ℕ) :=
  J.T₁ ∪ J.T₂ M idx ∪ J.Gin ∪ J.Att

variable {J : EInput} {M : MData} {idx : Sym2 ℕ → ℕ} (hJ : J.Valid) (hM : J.MValid M idx)
include hJ hM

theorem Mh_lt {f : Sym2 ℕ} (hf : f ∈ M.Mh) {v : ℕ} (hv : v ∈ f) : v < J.β := by
  simp only [MData.Mh, mem_biUnion, mem_univ, true_and, mem_range] at hf
  obtain ⟨t, k, hk, hf⟩ := hf
  rcases Mblock_vertex hJ hM hf hv with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact hM.mv_lt i
  · exact hM.wv_lt t k hk j

theorem Gatt_lt {f : Sym2 ℕ} (hf : f ∈ J.Gatt) {v : ℕ} (hv : v ∈ f) : v < J.bnd := by
  rcases mem_union.1 hf with hf | hf
  · exact (G_lt hJ hf v hv).trans_le (β_le_bnd hJ hM)
  · obtain ⟨e, he, hfe⟩ := mem_biUnion.1 hf
    rcases attE_vertex hfe hv with rfl | ⟨j, rfl⟩
    · exact (lo_lt hJ he).trans_le (β_le_bnd hJ hM)
    · exact a_lt (pairCode_lt_G hJ he) j

theorem Gin_vertex {f : Sym2 ℕ} (hf : f ∈ J.Gin) {v : ℕ} (hv : v ∈ f) :
    J.β ≤ v ∧ ∀ e j, v ≠ J.a e j := by
  have hs : v ∈ supp J.Gin := mem_supp.2 ⟨f, hf, hv⟩
  refine ⟨supp_Gin_ge hJ hs, fun e j h => ?_⟩
  obtain ⟨e', -, h' | h' | ⟨j', h'⟩⟩ := mem_supp_Gin hs <;> rw [h'] at h
  · exact κ_ne_a _ _ _ h
  · exact κ_ne_a _ _ _ h
  · exact u_ne_a _ _ _ _ h

theorem Gatt_vertex {f : Sym2 ℕ} (hf : f ∈ J.Gatt) : ∃ v ∈ f, v < J.β ∨ ∃ e j, v = J.a e j := by
  rcases mem_union.1 hf with hf | hf
  · induction f using Sym2.ind with
    | _ x y => exact ⟨x, Sym2.mem_mk_left _ _, Or.inl (G_lt hJ hf x (Sym2.mem_mk_left _ _))⟩
  · obtain ⟨e, -, hfe⟩ := mem_biUnion.1 hf
    obtain ⟨j, hj⟩ := mem_attE_a hfe
    exact ⟨_, hj, Or.inr ⟨e, j, rfl⟩⟩

theorem T₁_fresh {f : Sym2 ℕ} (hf : f ∈ J.T₁) : ∃ v ∈ f, J.bnd ≤ v :=
  TInput.T_fresh (I₁_valid hJ) hf

theorem T₁_lt {f : Sym2 ℕ} (hf : f ∈ J.T₁) {v : ℕ} (hv : v ∈ f) : v < J.b₂ :=
  TInput.T_lt (I₁_valid hJ) hf hv

theorem T₂_fresh {f : Sym2 ℕ} (hf : f ∈ J.T₂ M idx) : ∃ v ∈ f, J.b₂ ≤ v :=
  TInput.T_fresh (I₂_valid hJ hM) hf

theorem d_T₁_T₂ : Disjoint J.T₁ (J.T₂ M idx) := disjoint_left.2 fun f h₁ h₂ => by
  obtain ⟨v, hv, hb⟩ := T₂_fresh hJ hM h₂
  exact absurd (T₁_lt hJ hM h₁ hv) (not_lt.2 hb)

theorem d_T₁_Gin : Disjoint J.T₁ J.Gin := TInput.disjoint_T_H (I₁_valid hJ)

theorem d_T₁_Gatt : Disjoint J.T₁ J.Gatt := by
  have := TInput.disjoint_T_H' (I₁_valid hJ)
  rwa [I₁_H' hJ] at this

theorem d_T₂_Gin : Disjoint (J.T₂ M idx) J.Gin := TInput.disjoint_T_H (I₂_valid hJ hM)

theorem d_T₂_Mh : Disjoint (J.T₂ M idx) M.Mh := by
  have := TInput.disjoint_T_H' (I₂_valid hJ hM)
  rwa [I₂_H' hJ hM] at this

theorem d_T₁_Mh : Disjoint J.T₁ M.Mh := disjoint_left.2 fun f h₁ h₂ => by
  obtain ⟨v, hv, hb⟩ := T₁_fresh hJ hM h₁
  exact absurd ((Mh_lt hJ hM h₂ hv).trans_le (β_le_bnd hJ hM)) (not_lt.2 hb)

theorem d_T₂_Gatt : Disjoint (J.T₂ M idx) J.Gatt := disjoint_left.2 fun f h₂ h => by
  obtain ⟨v, hv, hb⟩ := T₂_fresh hJ hM h₂
  exact absurd ((Gatt_lt hJ hM h hv).trans_le (bnd_le_b₂ hJ hM)) (not_lt.2 hb)

theorem d_Gin_Gatt : Disjoint J.Gin J.Gatt := disjoint_left.2 fun f hin hatt => by
  obtain ⟨v, hv, hlt | ⟨e, j, rfl⟩⟩ := Gatt_vertex hJ hM hatt
  · exact absurd hlt (not_lt.2 (Gin_vertex hJ hM hin hv).1)
  · exact (Gin_vertex hJ hM hin hv).2 e j rfl

theorem d_Gin_Mh : Disjoint J.Gin M.Mh := disjoint_left.2 fun f hin hm => by
  induction f using Sym2.ind with
  | _ x y =>
    exact absurd (Mh_lt hJ hM hm (Sym2.mem_mk_left _ _))
      (not_lt.2 (Gin_vertex hJ hM hin (Sym2.mem_mk_left _ _)).1)

theorem d_Att_Mh : Disjoint J.Att M.Mh := disjoint_left.2 fun f ha hm => by
  obtain ⟨e, -, hfe⟩ := mem_biUnion.1 ha
  obtain ⟨j, hj⟩ := mem_attE_a hfe
  exact absurd (Mh_lt hJ hM hm hj) (not_lt.2 (a_ge e j))

theorem Att_sub_Gatt : J.Att ⊆ J.Gatt := subset_union_right

theorem hasTriDecomp_Att : HasTriDecomp J.Att := by
  classical
  refine HasTriDecomp.biUnion (fun e he => ?_) (fun e he e' he' hne =>
    (insert_attE_disjoint hJ he he' hne).mono (subset_insert _ _) (subset_insert _ _))
  have h2 := chi_ne_third hJ he
  have : J.attE e = triEdges (apex (lo e) s(J.a e (J.chi e), J.a e (third (J.clo e) (J.chi e)))) := by
    rw [triEdges_apex (lo_ne_a hJ he _) (lo_ne_a hJ he _) (fun h => h2 (a_inj h).2)]
    rfl
  rw [this]
  refine hasTriDecomp_triangle (card_apex ?_ ?_)
  · rw [Sym2.mk_isDiag_iff]; exact fun h => h2 (a_inj h).2
  · intro h
    rcases Sym2.mem_iff.1 h with h | h
    · exact lo_ne_a hJ he _ h
    · exact lo_ne_a hJ he _ h

theorem dec_T₁_Gin : HasTriDecomp (J.T₁ ∪ J.Gin) :=
  TData.hasTriDecomp_T_union (TInput.toTData_valid (I₁_valid hJ))

theorem dec_T₁_Gatt : HasTriDecomp (J.T₁ ∪ J.Gatt) := by
  have := TData.hasTriDecomp_T_union' (TInput.toTData_valid (I₁_valid hJ))
  rwa [I₁_H' hJ] at this

theorem dec_T₂_Gin : HasTriDecomp (J.T₂ M idx ∪ J.Gin) :=
  TData.hasTriDecomp_T_union (TInput.toTData_valid (I₂_valid hJ hM))

theorem dec_T₂_Mh : HasTriDecomp (J.T₂ M idx ∪ M.Mh) := by
  have := TData.hasTriDecomp_T_union' (TInput.toTData_valid (I₂_valid hJ hM))
  rwa [I₂_H' hJ hM] at this

/-- **Lemma 6.4, first half: `T_G ∪ G` decomposes into triangles.** -/
theorem hasTriDecomp_TG_union_G : HasTriDecomp (J.TG M idx ∪ J.G) := by
  have heq : J.TG M idx ∪ J.G = (J.T₁ ∪ J.Gatt) ∪ (J.T₂ M idx ∪ J.Gin) := by
    simp only [TG, Gatt]
    ac_rfl
  rw [heq]
  refine (dec_T₁_Gatt hJ hM).union (dec_T₂_Gin hJ hM) ?_
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨d_T₁_T₂ hJ hM, d_T₁_Gin hJ hM⟩,
    disjoint_union_right.2 ⟨(d_T₂_Gatt hJ hM).symm, (d_Gin_Gatt hJ hM).symm⟩⟩

/-- **Lemma 6.4, second half: `T_G ∪ M_h` decomposes into triangles.** -/
theorem hasTriDecomp_TG_union_Mh : HasTriDecomp (J.TG M idx ∪ M.Mh) := by
  have heq : J.TG M idx ∪ M.Mh = ((J.T₁ ∪ J.Gin) ∪ (J.T₂ M idx ∪ M.Mh)) ∪ J.Att := by
    simp only [TG]
    ac_rfl
  rw [heq]
  refine ((dec_T₁_Gin hJ hM).union (dec_T₂_Mh hJ hM) ?_).union (hasTriDecomp_Att hJ hM) ?_
  · refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨d_T₁_T₂ hJ hM, d_T₁_Mh hJ hM⟩,
      disjoint_union_right.2 ⟨(d_T₂_Gin hJ hM).symm, d_Gin_Mh hJ hM⟩⟩
  · have hA : J.Att ⊆ J.Gatt := subset_union_right
    refine disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨(d_T₁_Gatt hJ hM).mono_right hA,
      (d_Gin_Gatt hJ hM).mono_right hA⟩, disjoint_union_left.2
        ⟨(d_T₂_Gatt hJ hM).mono_right hA, (d_Att_Mh hJ hM).symm⟩⟩

end EInput

end BKLOT
