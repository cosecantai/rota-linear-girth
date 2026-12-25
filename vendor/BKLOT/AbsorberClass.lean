/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.AbsorberDegen

/-!
# The absorber is tripartite

The classes of the absorber are those of the `H`-frame (the classes of its second transformer)
below `top`, and those of the `h K₃`-frame above. Every edge of the absorber joins two different
classes, and the roots (the vertices of `H`) keep their classes. The only vertices below `top`
met by the `h K₃`-frame are those of `M_h`, where both frames have the extended classes `cc`.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace TInput

variable {I : TInput} (hI : I.Valid)
include hI

/-- A vertex of the transformer is a vertex of `H`, an image under `φ`, or fresh. -/
theorem T_vertex {f : Sym2 ℕ} (hf : f ∈ I.toTData.T I.H) {v : ℕ} (hv : v ∈ f) :
    v ∈ supp I.H ∨ (∃ x ∈ supp I.H, v = I.φ x) ∨ I.b ≤ v := by
  have hP : ∀ {x w}, x ∈ supp I.H → w ∈ I.toTData.Z I.H x ∪ I.toTData.S x → I.b ≤ w := by
    intro x w hx hw
    rcases mem_union.1 hw with hw | hw
    · obtain ⟨e, he, -, rfl⟩ := (mem_Z_iff hI).1 hw
      exact zv_ge hI e
    · exact S_ge hI hw
  rcases (mem_T hI).1 hf with ⟨x, hx, e, he, hxe, rfl⟩ | ⟨x, hx, e, he, hxe, rfl⟩ |
    ⟨x, hx, w, hw, (rfl | rfl)⟩ | ⟨x, hx, hf⟩ | ⟨x, hx, hf⟩ <;>
    (try rcases Sym2.mem_iff.1 hv with rfl | rfl)
  · exact Or.inl hx
  · exact Or.inr (Or.inr (zv_ge hI e))
  · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
  · exact Or.inr (Or.inr (zv_ge hI e))
  · exact Or.inl hx
  · exact Or.inr (Or.inr (S_ge hI hw))
  · exact Or.inr (Or.inl ⟨x, hx, rfl⟩)
  · exact Or.inr (Or.inr (S_ge hI hw))
  · exact Or.inr (Or.inr (hP hx ((M₁_pm hI hx).1 f hf |>.2 v hv)))
  · exact Or.inr (Or.inr (S_ge hI ((M₂_pm hI x).1 f hf |>.2 v hv)))

end TInput

namespace EInput

section Frame

variable {J : EInput} {M : MData} {idx : Sym2 ℕ → ℕ}

theorem β_le_bnd' : J.β ≤ J.bnd := by unfold bnd; omega
theorem bnd_le_b₂' : J.bnd ≤ J.b₂ := by unfold b₂; omega

theorem I₂_fcls_lt_b₂ {v : ℕ} (hv : v < J.b₂) : (J.I₂ M idx).fcls v = J.I₁.fcls v :=
  TInput.fcls_lt hv

theorem I₁_fcls_lt_bnd {v : ℕ} (hv : v < J.bnd) : J.I₁.fcls v = J.ccls v :=
  TInput.fcls_lt hv

theorem I₂_fcls_ccls {v : ℕ} (hv : v < J.bnd) : (J.I₂ M idx).fcls v = J.ccls v := by
  rw [I₂_fcls_lt_b₂ (hv.trans_le bnd_le_b₂'), I₁_fcls_lt_bnd hv]

theorem I₂_fcls_lt_β {v : ℕ} (hv : v < J.β) : (J.I₂ M idx).fcls v = J.c v := by
  rw [I₂_fcls_ccls (hv.trans_le β_le_bnd'), ccls_lt hv]

variable (hJ : J.Valid)
include hJ

theorem cross_Att {u v : ℕ} (h : s(u, v) ∈ J.Att) : J.ccls u ≠ J.ccls v := by
  obtain ⟨e, he, hfe⟩ := mem_biUnion.1 h
  have hlo : J.ccls (lo e) = J.clo e := ccls_lt (lo_lt hJ he)
  have h1 := clo_ne_chi hJ he
  have h2 : J.clo e ≠ third (J.clo e) (J.chi e) := (fin3_third_ne_left _ _ h1).symm
  have h3 : J.chi e ≠ third (J.clo e) (J.chi e) := (fin3_third_ne_right _ _ h1).symm
  rcases mem_attE.1 hfe with h' | h' | h' <;>
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp only [hlo, ccls_a]
  all_goals first | exact h1 | exact h1.symm | exact h2 | exact h2.symm | exact h3 | exact h3.symm

variable (hM : J.MValid M idx)
include hM

/-- **Every edge of the `(G, M_h)`-transformer joins two different classes.** -/
theorem cross_TG {u v : ℕ} (h : s(u, v) ∈ J.TG M idx) :
    (J.I₂ M idx).fcls u ≠ (J.I₂ M idx).fcls v := by
  simp only [TG, mem_union] at h
  rcases h with ((h | h) | h) | h
  · rw [I₂_fcls_lt_b₂ (T₁_lt hJ hM h (Sym2.mem_mk_left _ _)),
      I₂_fcls_lt_b₂ (T₁_lt hJ hM h (Sym2.mem_mk_right _ _))]
    exact TInput.cross_T (I₁_valid hJ) h
  · exact TInput.cross_T (I₂_valid hJ hM) h
  · rw [I₂_fcls_ccls (supp_Gin_lt hJ (mem_supp.2 ⟨_, h, Sym2.mem_mk_left _ _⟩)),
      I₂_fcls_ccls (supp_Gin_lt hJ (mem_supp.2 ⟨_, h, Sym2.mem_mk_right _ _⟩))]
    exact (I₁_valid hJ).cross u v h
  · rw [I₂_fcls_ccls (Gatt_lt hJ hM (mem_union_right _ h) (Sym2.mem_mk_left _ _)),
      I₂_fcls_ccls (Gatt_lt hJ hM (mem_union_right _ h) (Sym2.mem_mk_right _ _))]
    exact cross_Att hJ h

/-- A vertex of the transformer is above `β`, a vertex of `G`, or a vertex of `M_h`. -/
theorem TG_vertex {f : Sym2 ℕ} (hf : f ∈ J.TG M idx) {v : ℕ} (hv : v ∈ f) :
    J.β ≤ v ∨ v ∈ supp J.G ∨ ∃ x ∈ supp J.Gin, v = J.φ₂ M idx x := by
  have hβb := β_le_bnd hJ hM
  simp only [TG, mem_union] at hf
  rcases hf with ((h | h) | h) | h
  · rcases TInput.T_vertex (I₁_valid hJ) h hv with h1 | ⟨x, hx, hvx⟩ | h1
    · exact Or.inl (supp_Gin_ge hJ h1)
    · replace hvx : v = J.φ₁ x := hvx
      obtain ⟨e, he, h2 | h2 | ⟨j, h2⟩⟩ := mem_supp_Gin hx <;> rw [h2] at hvx
      · rw [φ₁_κ] at hvx
        exact Or.inr (Or.inl (mem_supp.2 ⟨e, he, hvx ▸ lo_mem e⟩))
      · rw [φ₁_κ] at hvx
        exact Or.inr (Or.inl (mem_supp.2 ⟨e, he, hvx ▸ hi_mem e⟩))
      · rw [φ₁_u] at hvx
        split_ifs at hvx
        · exact Or.inr (Or.inl (mem_supp.2 ⟨e, he, hvx ▸ lo_mem e⟩))
        · exact Or.inl (hvx ▸ a_ge e j)
    · exact Or.inl (hβb.trans h1)
  · rcases TInput.T_vertex (I₂_valid hJ hM) h hv with h1 | ⟨x, hx, hvx⟩ | h1
    · exact Or.inl (supp_Gin_ge hJ h1)
    · exact Or.inr (Or.inr ⟨x, hx, hvx⟩)
    · exact Or.inl ((hβb.trans (bnd_le_b₂ hJ hM)).trans h1)
  · exact Or.inl (Gin_vertex hJ hM h hv).1
  · obtain ⟨e, he, hfe⟩ := mem_biUnion.1 h
    rcases attE_vertex hfe hv with rfl | ⟨j, rfl⟩
    · exact Or.inr (Or.inl (mem_supp.2 ⟨e, he, lo_mem e⟩))
    · exact Or.inl (a_ge e j)

end Frame

variable (J : EInput)

/-- **The classes of the absorber.** -/
noncomputable def clsA (idx : Sym2 ℕ → ℕ) (v : ℕ) : Fin 3 :=
  if v < J.top then (J.JH.I₂ J.MA idx).fcls v else (J.JK.I₂ J.MA J.idxK).fcls v

variable {J} {idx : Sym2 ℕ → ℕ}

theorem clsA_lt_JHβ {v : ℕ} (hv : v < J.JH.β) : J.clsA idx v = J.cc v := by
  rw [clsA, if_pos (hv.trans_le J.JHβ_le_top)]
  exact I₂_fcls_lt_β hv

/-- **The roots keep their classes.** -/
theorem clsA_lt_β {v : ℕ} (hv : v < J.β) : J.clsA idx v = J.c v := by
  rw [clsA_lt_JHβ (hv.trans_le J.β_le_JHβ), cc_lt hv]

theorem clsA_K {v : ℕ} (h1 : J.top ≤ v) (h2 : v < J.JK.β) : J.clsA idx v = J.cc v := by
  rw [clsA, if_neg (not_lt.2 h1)]
  exact I₂_fcls_lt_β h2

theorem KA_ge {f : Sym2 ℕ} (hf : f ∈ J.KA) {w : ℕ} (hw : w ∈ f) : J.top ≤ w := by
  obtain ⟨k, -, i, rfl⟩ := supp_KA (mem_supp.2 ⟨f, hf, hw⟩)
  unfold kv
  omega

variable (hJ : J.Valid) (hM : J.JH.MValid J.MA idx)
include hJ hM

theorem clsA_mv (i : Fin 3) : J.clsA idx (J.MA.mv i) = i := by
  rw [clsA_lt_JHβ (hM.mv_lt i)]
  exact hM.mv_cls i

theorem clsA_wv (t : Fin 3) {k : ℕ} (hk : k < J.hA) (j : Fin 3) :
    J.clsA idx (J.MA.wv t k j) = j := by
  rw [clsA_lt_JHβ (hM.wv_lt t k hk j)]
  exact hM.wv_cls t k hk j

theorem clsA_TK {f : Sym2 ℕ} (hf : f ∈ J.JK.TG J.MA J.idxK) {w : ℕ} (hw : w ∈ f) :
    J.clsA idx w = (J.JK.I₂ J.MA J.idxK).fcls w := by
  have hMK := JK_mvalid hM
  by_cases ht : J.top ≤ w
  · rw [clsA, if_neg (not_lt.2 ht)]
  · push_neg at ht
    rcases TG_vertex J.JK_valid hMK hf hw with h | h | ⟨x, hx, rfl⟩
    · exact absurd (J.top_le_JKβ.trans h) (not_le.2 ht)
    · obtain ⟨g, hg, hwg⟩ := mem_supp.1 h
      exact absurd (KA_ge hg hwg) (not_le.2 ht)
    · have hlt : J.JK.φ₂ J.MA J.idxK x < J.JH.β := by
        obtain ⟨e, he, h2 | h2 | ⟨j, h2⟩⟩ := mem_supp_Gin hx <;> subst h2
        · rw [φ₂_κ]; exact hM.mv_lt _
        · rw [φ₂_κ]; exact hM.mv_lt _
        · rw [φ₂_u]; exact hM.wv_lt _ _ (hMK.idx_lt e he) _
      rw [clsA_lt_JHβ hlt]
      exact (I₂_fcls_lt_β (hlt.trans_le (J.JHβ_le_top.trans J.top_le_JKβ))).symm

/-- **Every edge of the absorber joins two different classes.** -/
theorem cross_absorber {u v : ℕ} (h : s(u, v) ∈ J.absorber idx) :
    J.clsA idx u ≠ J.clsA idx v := by
  have hJH := JH_valid hJ
  have hMK := JK_mvalid hM
  simp only [absorber, mem_union] at h
  rcases h with ((h | h) | h) | h
  · have bt : Below J.top (J.JH.TG J.MA idx) := by unfold top; exact below_TG hJH hM
    rw [clsA, if_pos (bt _ h u (Sym2.mem_mk_left _ _)), clsA,
      if_pos (bt _ h v (Sym2.mem_mk_right _ _))]
    exact cross_TG hJH hM h
  · rw [clsA_TK hJ hM h (Sym2.mem_mk_left _ _), clsA_TK hJ hM h (Sym2.mem_mk_right _ _)]
    exact cross_TG J.JK_valid hMK h
  · simp only [MData.Mh, mem_biUnion, mem_univ, true_and, mem_range] at h
    obtain ⟨t, k, hk, hf⟩ := h
    simp only [MData.Mblock, mem_insert, mem_singleton] at hf
    rcases hf with h' | h' | h' | h' <;> rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [clsA_mv hJ hM, clsA_wv hJ hM _ hk] <;> clear h' <;> revert t <;> decide
  · rw [clsA_K (KA_ge h (Sym2.mem_mk_left _ _)) (J.below_KA _ h u (Sym2.mem_mk_left _ _)),
      clsA_K (KA_ge h (Sym2.mem_mk_right _ _)) (J.below_KA _ h v (Sym2.mem_mk_right _ _))]
    exact J.JK_valid.cross u v h

end EInput

end BKLOT
