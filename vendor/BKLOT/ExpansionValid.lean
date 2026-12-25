/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ExpansionBasic

/-!
# Classes and supports of the expansion

The classes `c` extend above `β`: `κ x` has class `c x`, and `u e j`, `a e j` have class `j`.
The vertices of `Gin` are the copies of the ends of the edges of `G` and their expansion
vertices.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace EInput

/-- Reduction modulo `3`. -/
def toFin3 (n : ℕ) : Fin 3 := ⟨n % 3, Nat.mod_lt _ (by norm_num)⟩

theorem toFin3_val (j : Fin 3) : toFin3 (j : ℕ) = j := Fin.ext (Nat.mod_eq_of_lt j.2)

variable (J : EInput)

/-- The classes of all vertices. -/
def ccls (v : ℕ) : Fin 3 :=
  if v < J.β then J.c v
  else if (v - J.β) % 3 = 0 then J.c ((v - J.β) / 3)
  else toFin3 (Nat.unpair ((v - J.β) / 3)).2

variable {J}

theorem ccls_lt {v : ℕ} (hv : v < J.β) : J.ccls v = J.c v := by
  unfold ccls; rw [if_pos hv]

theorem ccls_κ (x : ℕ) : J.ccls (J.κ x) = J.c x := by
  unfold ccls
  rw [if_neg (by unfold κ; omega), κ_sub, if_pos (by omega)]
  congr 1; omega

theorem ccls_u (e : Sym2 ℕ) (j : Fin 3) : J.ccls (J.u e j) = j := by
  unfold ccls
  rw [if_neg (by unfold u; omega), u_sub, if_neg (by omega),
    show (3 * slot e j + 1) / 3 = slot e j by omega, unpair_slot]
  exact toFin3_val j

theorem ccls_a (e : Sym2 ℕ) (j : Fin 3) : J.ccls (J.a e j) = j := by
  unfold ccls
  rw [if_neg (by unfold a; omega), show J.a e j - J.β = 3 * slot e j + 2 by unfold a; omega,
    if_neg (by omega), show (3 * slot e j + 2) / 3 = slot e j by omega, unpair_slot]
  exact toFin3_val j

theorem mem_Gin {f : Sym2 ℕ} : f ∈ J.Gin ↔ ∃ e ∈ J.G, f ∈ J.expE e := by
  simp [Gin]

theorem mem_supp_Gin {v : ℕ} (hv : v ∈ supp J.Gin) :
    ∃ e ∈ J.G, v = J.κ (lo e) ∨ v = J.κ (hi e) ∨ ∃ j, v = J.u e j := by
  obtain ⟨f, hf, hvf⟩ := mem_supp.1 hv
  obtain ⟨e, he, hfe⟩ := mem_Gin.1 hf
  refine ⟨e, he, ?_⟩
  rcases mem_expE.1 hfe with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hvf with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · exact Or.inr (Or.inr ⟨_, rfl⟩)
  · exact Or.inr (Or.inl rfl)

theorem third_ne_left (i j : Fin 3) (h : i ≠ j) : third i j ≠ i := by
  unfold third; revert i j; decide

theorem third_ne_right (i j : Fin 3) (h : i ≠ j) : third i j ≠ j := by
  unfold third; revert i j; decide

variable (hJ : J.Valid)
include hJ

theorem lo_lt {e : Sym2 ℕ} (he : e ∈ J.G) : lo e < J.β :=
  hJ.lt_β _ (mem_supp.2 ⟨e, he, lo_mem e⟩)

theorem hi_lt {e : Sym2 ℕ} (he : e ∈ J.G) : hi e < J.β :=
  hJ.lt_β _ (mem_supp.2 ⟨e, he, hi_mem e⟩)

theorem pairCode_lt_G {e : Sym2 ℕ} (he : e ∈ J.G) : pairCode e < J.β ^ 2 := by
  rw [← mk_lo_hi e]
  exact pairCode_lt (lo_lt hJ he) (hi_lt hJ he)

theorem clo_ne_chi {e : Sym2 ℕ} (he : e ∈ J.G) : J.clo e ≠ J.chi e := by
  have := hJ.cross (lo e) (hi e) (by rw [mk_lo_hi]; exact he)
  exact this

theorem supp_Gin_lt {v : ℕ} (hv : v ∈ supp J.Gin) : v < J.bnd := by
  obtain ⟨e, he, rfl | rfl | ⟨j, rfl⟩⟩ := mem_supp_Gin hv
  · exact κ_lt (lo_lt hJ he)
  · exact κ_lt (hi_lt hJ he)
  · exact u_lt (pairCode_lt_G hJ he) j

theorem supp_Gin_ge {v : ℕ} (hv : v ∈ supp J.Gin) : J.β ≤ v := by
  obtain ⟨e, he, rfl | rfl | ⟨j, rfl⟩⟩ := mem_supp_Gin hv
  · exact κ_ge _
  · exact κ_ge _
  · exact u_ge _ _

end EInput

end BKLOT
