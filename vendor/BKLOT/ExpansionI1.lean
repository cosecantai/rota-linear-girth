/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ExpansionImage

/-!
# The first transformer input: `Gin` identified onto `Gatt`

`I₁ = ⟨Gin, ccls, φ₁, bnd⟩` is the input of the transformer of Lemma 6.4 between `Gin` (a copy of
the expansion of `G`) and `Gatt` (`G` with a triangle attached to every edge). This file proves the
conditions of `TInput.Valid` other than divisibility.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace EInput

/-- The first transformer input. -/
def I₁ (J : EInput) : TInput := ⟨J.Gin, J.ccls, J.φ₁, J.bnd⟩

variable {J : EInput} (hJ : J.Valid)
include hJ

theorem Gin_loopless {f : Sym2 ℕ} (hf : f ∈ J.Gin) : ¬ f.IsDiag := by
  obtain ⟨e, he, hfe⟩ := mem_Gin.1 hf
  have h1 := clo_ne_chi hJ he
  have h2 := chi_ne_third hJ he
  have h3 := clo_ne_third hJ he
  rcases mem_expE.1 hfe with rfl | rfl | rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
  · exact κ_ne_u _ _ _
  · exact fun h => h2 (u_inj h).2
  · exact fun h => h3 (u_inj h).2.symm
  · exact fun h => κ_ne_u _ _ _ h.symm

theorem Gin_cross {f : Sym2 ℕ} (hf : f ∈ J.Gin) {p q : ℕ} (hpq : f = s(p, q)) :
    J.ccls p ≠ J.ccls q := by
  obtain ⟨e, he, hfe⟩ := mem_Gin.1 hf
  have h1 := clo_ne_chi hJ he
  have h2 := chi_ne_third hJ he
  have h3 := clo_ne_third hJ he
  have key : ∀ a b : ℕ, J.ccls a ≠ J.ccls b → s(a, b) = s(p, q) → J.ccls p ≠ J.ccls q := by
    intro a b hab h
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab
    · exact hab.symm
  rcases mem_expE.1 hfe with rfl | rfl | rfl | rfl
  · refine key _ _ ?_ hpq
    rw [ccls_κ, ccls_u]; exact h1
  · refine key _ _ ?_ hpq
    rw [ccls_u, ccls_u]; exact h2
  · refine key _ _ ?_ hpq
    rw [ccls_u, ccls_u]; exact h3.symm
  · refine key _ _ ?_ hpq
    rw [ccls_u, ccls_κ]; exact h1

theorem insert_attE_loopless {e : Sym2 ℕ} (he : e ∈ J.G) {g : Sym2 ℕ}
    (hg : g ∈ insert e (J.attE e)) : ¬ g.IsDiag := by
  rcases mem_insert.1 hg with rfl | hg
  · exact hJ.loopless g he
  · have h2 := chi_ne_third hJ he
    rcases mem_attE.1 hg with rfl | rfl | rfl <;> rw [Sym2.mk_isDiag_iff]
    · exact lo_ne_a hJ he _
    · exact lo_ne_a hJ he _
    · exact fun h => h2 (a_inj h).2

theorem map_loopless {f : Sym2 ℕ} (hf : f ∈ J.Gin) : ¬ (f.map J.φ₁).IsDiag := by
  obtain ⟨e, he, hfe⟩ := mem_Gin.1 hf
  refine insert_attE_loopless hJ he ?_
  rw [← image_expE hJ he]
  exact mem_image_of_mem _ hfe

/-- The image of a vertex of `Gin` under `φ₁` is a vertex of `G` or an attached vertex. -/
theorem φ₁_supp {x : ℕ} (hx : x ∈ supp J.Gin) :
    (J.φ₁ x < J.β) ∨ ∃ e ∈ J.G, ∃ j, J.φ₁ x = J.a e j := by
  obtain ⟨e, he, rfl | rfl | ⟨j, rfl⟩⟩ := mem_supp_Gin hx
  · rw [φ₁_κ]; exact Or.inl (lo_lt hJ he)
  · rw [φ₁_κ]; exact Or.inl (hi_lt hJ he)
  · rw [φ₁_u]
    split_ifs
    · exact Or.inl (lo_lt hJ he)
    · exact Or.inr ⟨e, he, j, rfl⟩

theorem φ₁_ne {x : ℕ} (hx : x ∈ supp J.Gin) {y : ℕ} (hy : y ∈ supp J.Gin) : J.φ₁ x ≠ y := by
  intro h
  rcases φ₁_supp hJ hx with hlt | ⟨e, -, j, ha⟩
  · exact absurd (h ▸ hlt) (not_lt.2 (supp_Gin_ge hJ hy))
  · obtain ⟨e', -, rfl | rfl | ⟨j', rfl⟩⟩ := mem_supp_Gin hy
    · exact κ_ne_a _ _ _ (h.symm.trans ha)
    · exact κ_ne_a _ _ _ (h.symm.trans ha)
    · exact u_ne_a _ _ _ _ (h.symm.trans ha)

theorem φ₁_cls {x : ℕ} (hx : x ∈ supp J.Gin) : J.ccls (J.φ₁ x) = J.ccls x := by
  obtain ⟨e, he, rfl | rfl | ⟨j, rfl⟩⟩ := mem_supp_Gin hx
  · rw [φ₁_κ, ccls_κ, ccls_lt (lo_lt hJ he)]
  · rw [φ₁_κ, ccls_κ, ccls_lt (hi_lt hJ he)]
  · rw [φ₁_u, ccls_u]
    split_ifs with h
    · rw [ccls_lt (lo_lt hJ he), h]; rfl
    · exact ccls_a _ _

theorem φ₁_lt_bnd {x : ℕ} (hx : x ∈ supp J.Gin) : J.φ₁ x < J.bnd := by
  rcases φ₁_supp hJ hx with hlt | ⟨e, he, j, ha⟩
  · exact hlt.trans_le (by unfold bnd; omega)
  · rw [ha]; exact a_lt (pairCode_lt_G hJ he) j

end EInput

end BKLOT
