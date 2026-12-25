/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ExpansionM

/-!
# The second transformer input: `Gin` identified onto `M_h`

`I₂ = ⟨Gin, I₁.fcls, φ₂, b₂⟩`, where `b₂ = bnd + 17 bnd²` lies above every fresh vertex of the
first transformer (so the two transformers use disjoint fresh vertices), and the classes are those
of the first transformer (so a single class function serves both).
-/

@[expose] public section

open Finset

namespace BKLOT

namespace EInput

/-- The conditions on the data of `M_h` and the enumeration of edges. -/
structure MValid (J : EInput) (M : MData) (idx : Sym2 ℕ → ℕ) : Prop where
  mv_lt : ∀ j, M.mv j < J.β
  wv_lt : ∀ t, ∀ k < M.h, ∀ j, M.wv t k j < J.β
  mv_cls : ∀ j, J.c (M.mv j) = j
  wv_cls : ∀ t, ∀ k < M.h, ∀ j, J.c (M.wv t k j) = j
  wv_inj : ∀ t t' k k' j j', k < M.h → k' < M.h → M.wv t k j = M.wv t' k' j' →
    t = t' ∧ k = k' ∧ j = j'
  mv_ne_wv : ∀ i t k j, k < M.h → M.mv i ≠ M.wv t k j
  idx_lt : ∀ e ∈ J.G, idx e < M.h
  idx_inj : ∀ e ∈ J.G, ∀ e' ∈ J.G, J.typ e = J.typ e' → idx e = idx e' → e = e'
  idx_surj : ∀ t, ∀ k < M.h, ∃ e ∈ J.G, J.typ e = t ∧ idx e = k

/-- The base of the second transformer, above the fresh vertices of the first. -/
def b₂ (J : EInput) : ℕ := J.bnd + 17 * J.bnd ^ 2

/-- The second transformer input. -/
noncomputable def I₂ (J : EInput) (M : MData) (idx : Sym2 ℕ → ℕ) : TInput :=
  ⟨J.Gin, J.I₁.fcls, J.φ₂ M idx, J.b₂⟩

variable {J : EInput} {M : MData} {idx : Sym2 ℕ → ℕ} (hJ : J.Valid) (hM : J.MValid M idx)
include hJ hM

theorem bnd_le_b₂ : J.bnd ≤ J.b₂ := by unfold b₂; omega
theorem β_le_bnd : J.β ≤ J.bnd := by unfold bnd; omega

theorem fcls_eq {v : ℕ} (hv : v < J.bnd) : J.I₁.fcls v = J.ccls v := TInput.fcls_lt hv

theorem Mblock_loopless {t : Fin 3} {k : ℕ} (hk : k < M.h) {f : Sym2 ℕ} (hf : f ∈ M.Mblock t k) :
    ¬ f.IsDiag := by
  have h1 : ∀ i : Fin 3, i + 2 ≠ i := by decide
  have h2 : ∀ i : Fin 3, i ≠ i + 1 := by decide
  simp only [MData.Mblock, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
  · exact hM.mv_ne_wv _ _ _ _ hk
  · exact fun h => h1 t (hM.wv_inj _ _ _ _ _ _ hk hk h).2.2
  · exact fun h => h2 t (hM.wv_inj _ _ _ _ _ _ hk hk h).2.2
  · exact fun h => hM.mv_ne_wv _ _ _ _ hk h.symm

theorem Mblock_wv {t : Fin 3} {k : ℕ} {f : Sym2 ℕ} (hf : f ∈ M.Mblock t k) :
    ∃ j, M.wv t k j ∈ f := by
  simp only [MData.Mblock, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · exact ⟨_, Sym2.mem_mk_right _ _⟩
  · exact ⟨_, Sym2.mem_mk_left _ _⟩
  · exact ⟨_, Sym2.mem_mk_left _ _⟩
  · exact ⟨_, Sym2.mem_mk_left _ _⟩

theorem Mblock_vertex {t : Fin 3} {k : ℕ} {f : Sym2 ℕ} (hf : f ∈ M.Mblock t k) {v : ℕ}
    (hv : v ∈ f) : (∃ i, v = M.mv i) ∨ ∃ j, v = M.wv t k j := by
  simp only [MData.Mblock, mem_insert, mem_singleton] at hf
  rcases hf with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hv with rfl | rfl
  all_goals first | exact Or.inl ⟨_, rfl⟩ | exact Or.inr ⟨_, rfl⟩

theorem Mblock_disjoint {t t' : Fin 3} {k k' : ℕ} (hk : k < M.h) (hk' : k' < M.h)
    (hne : (t, k) ≠ (t', k')) : Disjoint (M.Mblock t k) (M.Mblock t' k') := by
  refine disjoint_left.2 fun f hf hf' => hne ?_
  obtain ⟨j, hj⟩ := Mblock_wv hJ hM hf
  rcases Mblock_vertex hJ hM hf' hj with ⟨i, hi⟩ | ⟨j', hj'⟩
  · exact absurd hi.symm (hM.mv_ne_wv _ _ _ _ hk)
  · obtain ⟨h1, h2, -⟩ := hM.wv_inj _ _ _ _ _ _ hk hk' hj'
    rw [h1, h2]

theorem card_Mblock {t : Fin 3} {k : ℕ} (hk : k < M.h) : #(M.Mblock t k) = 4 := by
  have h1 : ∀ i : Fin 3, i + 2 ≠ i := by decide
  have h2 : ∀ i : Fin 3, i ≠ i + 1 := by decide
  have h3 : ∀ i : Fin 3, i + 1 ≠ i + 2 := by decide
  have wi := fun {a b c d : Fin 3} {x y : ℕ} (h : M.wv a x c = M.wv b y d) (hx : x < M.h)
    (hy : y < M.h) => hM.wv_inj _ _ _ _ _ _ hx hy h
  have mw := fun (i a : Fin 3) (j : Fin 3) => hM.mv_ne_wv i a k j hk
  unfold MData.Mblock
  rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
  · intro h
    rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact h2 t (wi h5 hk hk).2.2
    · exact mw _ _ _ h5.symm
  · simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact h1 t (wi h5 hk hk).2.2
      · exact h3 t (wi h5 hk hk).2.2.symm
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact h3 t (wi h5 hk hk).2.2.symm
      · exact mw _ _ _ h5.symm
  · simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact mw _ _ _ h5
      · exact mw _ _ _ h5
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact mw _ _ _ h5
      · exact mw _ _ _ h5
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨-, h5⟩
      · exact mw _ _ _ h5
      · exact h3 t (wi h5 hk hk).2.2.symm

/-- The image of `Gin` under `φ₂`, edge by edge. -/
theorem image_Gin_φ₂ :
    J.Gin.image (Sym2.map (J.φ₂ M idx)) = J.G.biUnion fun e => M.Mblock (J.typ e) (idx e) := by
  rw [Gin, biUnion_image]
  exact biUnion_congr rfl fun e he => image_expE_φ₂ (clo_ne_chi hJ he)

theorem biUnion_Mblock_eq_Mh : (J.G.biUnion fun e => M.Mblock (J.typ e) (idx e)) = M.Mh := by
  ext f
  simp only [mem_biUnion, MData.Mh, mem_univ, true_and, mem_range]
  constructor
  · rintro ⟨e, he, hf⟩
    exact ⟨J.typ e, idx e, hM.idx_lt e he, hf⟩
  · rintro ⟨t, k, hk, hf⟩
    obtain ⟨e, he, rfl, rfl⟩ := hM.idx_surj t k hk
    exact ⟨e, he, hf⟩

theorem card_biUnion_Mblock :
    #(J.G.biUnion fun e => M.Mblock (J.typ e) (idx e)) = 4 * #J.G := by
  rw [card_biUnion (fun e he e' he' hne => Mblock_disjoint hJ hM (hM.idx_lt e he)
      (hM.idx_lt e' he') (fun h => hne (hM.idx_inj e he e' he' (Prod.mk.inj h).1
        (Prod.mk.inj h).2))),
    sum_congr rfl fun e he => card_Mblock hJ hM (hM.idx_lt e he), sum_const, smul_eq_mul,
    mul_comm]

theorem φ₂_injOn : Set.InjOn (Sym2.map (J.φ₂ M idx)) J.Gin :=
  card_image_iff.1 (by rw [image_Gin_φ₂ hJ hM, card_biUnion_Mblock hJ hM, card_Gin hJ])

theorem φ₂_map_loopless {f : Sym2 ℕ} (hf : f ∈ J.Gin) : ¬ (f.map (J.φ₂ M idx)).IsDiag := by
  obtain ⟨e, he, hfe⟩ := mem_Gin.1 hf
  refine Mblock_loopless hJ hM (t := J.typ e) (hM.idx_lt e he) ?_
  rw [← image_expE_φ₂ (clo_ne_chi hJ he)]
  exact mem_image_of_mem _ hfe

theorem φ₂_supp {x : ℕ} (hx : x ∈ supp J.Gin) :
    J.φ₂ M idx x < J.β ∧ J.c (J.φ₂ M idx x) = J.ccls x := by
  obtain ⟨e, he, rfl | rfl | ⟨j, rfl⟩⟩ := mem_supp_Gin hx
  · rw [φ₂_κ, ccls_κ]; exact ⟨hM.mv_lt _, hM.mv_cls _⟩
  · rw [φ₂_κ, ccls_κ]; exact ⟨hM.mv_lt _, hM.mv_cls _⟩
  · rw [φ₂_u, ccls_u]
    exact ⟨hM.wv_lt _ _ (hM.idx_lt e he) _, hM.wv_cls _ _ (hM.idx_lt e he) _⟩

theorem I₂_nb (x : ℕ) (i : Fin 3) : (J.I₂ M idx).nb x i = J.I₁.nb x i := by
  change ((supp J.Gin).filter fun y => s(x, y) ∈ J.Gin ∧ J.I₁.fcls y = i) =
    (supp J.Gin).filter fun y => s(x, y) ∈ J.Gin ∧ J.ccls y = i
  refine filter_congr fun y hy => ?_
  rw [fcls_eq hJ hM (supp_Gin_lt hJ hy)]

/-- **The second transformer input is valid**: `Gin` with `φ₂` onto `M_h`. -/
theorem I₂_valid : (J.I₂ M idx).Valid where
  loopless := fun e he => Gin_loopless hJ he
  cross := fun x y h => by
    change J.I₁.fcls x ≠ J.I₁.fcls y
    have hx := supp_Gin_lt hJ (mem_supp.2 ⟨_, h, Sym2.mem_mk_left _ _⟩)
    have hy := supp_Gin_lt hJ (mem_supp.2 ⟨_, h, Sym2.mem_mk_right _ _⟩)
    rw [fcls_eq hJ hM hx, fcls_eq hJ hM hy]
    exact Gin_cross hJ h rfl
  divisible := fun x hx => by
    change #((J.I₂ M idx).nb x (J.I₁.fcls x + 1)) = #((J.I₂ M idx).nb x (J.I₁.fcls x + 2))
    rw [I₂_nb hJ hM, I₂_nb hJ hM, fcls_eq hJ hM (supp_Gin_lt hJ hx)]
    exact I₁_divisible hJ hx
  map_loopless := fun e he => φ₂_map_loopless hJ hM he
  map_inj := φ₂_injOn hJ hM
  φ_ne := fun x hx y hy h => by
    have := (φ₂_supp hJ hM hx).1
    change J.φ₂ M idx x = y at h
    rw [h] at this
    exact absurd this (not_lt.2 (supp_Gin_ge hJ hy))
  φ_cls := fun x hx => by
    change J.I₁.fcls (J.φ₂ M idx x) = J.I₁.fcls x
    obtain ⟨hlt, hc⟩ := φ₂_supp hJ hM hx
    rw [fcls_eq hJ hM (hlt.trans_le (β_le_bnd hJ hM)), fcls_eq hJ hM (supp_Gin_lt hJ hx),
      ccls_lt hlt, hc]
  lt_b := fun x hx => (supp_Gin_lt hJ hx).trans_le (bnd_le_b₂ hJ hM)
  φ_lt_b := fun x hx =>
    ((φ₂_supp hJ hM hx).1.trans_le (β_le_bnd hJ hM)).trans_le (bnd_le_b₂ hJ hM)

/-- The image of the second transformer input is `M_h`. -/
theorem I₂_H' : (J.I₂ M idx).toTData.H' (J.I₂ M idx).H = M.Mh := by
  change J.Gin.image (Sym2.map (J.φ₂ M idx)) = M.Mh
  rw [image_Gin_φ₂ hJ hM, biUnion_Mblock_eq_Mh hJ hM]

end EInput

end BKLOT
