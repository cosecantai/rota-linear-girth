/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.AbsorberSize

/-!
# Relabelling an edge set of the host onto an initial segment of `ℕ`

An edge set `H` of a host type `W` with `k` vertices is relabelled onto `{0, …, k - 1}` by an
enumeration `enc` of its vertices, with inverse `dec`. A tripartite `K₃`-divisible `H` becomes a
valid expansion input with base `k`, whose image under `dec` is `H` again.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [DecidableEq W]

/-- The vertices of an edge set. -/
def vset (H : Finset (Sym2 W)) : Finset W := H.biUnion Sym2.toFinset

@[simp] theorem mem_vset {H : Finset (Sym2 W)} {x : W} : x ∈ vset H ↔ ∃ e ∈ H, x ∈ e := by
  simp [vset]

variable (H : Finset (Sym2 W)) (w₀ : W)

/-- The enumeration of the vertices of `H`. -/
noncomputable def enc (x : W) : ℕ :=
  if hx : x ∈ vset H then ((vset H).equivFin ⟨x, hx⟩ : ℕ) else #(vset H)

/-- Its inverse. -/
noncomputable def dec (i : ℕ) : W :=
  if hi : i < #(vset H) then ((vset H).equivFin.symm ⟨i, hi⟩ : W) else w₀

variable {H}

theorem enc_lt {x : W} (hx : x ∈ vset H) : enc H x < #(vset H) := by
  rw [enc, dif_pos hx]
  exact Fin.isLt _

theorem dec_enc {x : W} (hx : x ∈ vset H) : dec H w₀ (enc H x) = x := by
  have h1 : enc H x = ((vset H).equivFin ⟨x, hx⟩ : ℕ) := by rw [enc, dif_pos hx]
  rw [dec, dif_pos (enc_lt hx)]
  have : (⟨enc H x, enc_lt hx⟩ : Fin #(vset H)) = (vset H).equivFin ⟨x, hx⟩ := Fin.ext h1
  rw [this, Equiv.symm_apply_apply]

theorem dec_mem {i : ℕ} (hi : i < #(vset H)) : dec H w₀ i ∈ vset H := by
  rw [dec, dif_pos hi]
  exact Finset.coe_mem _

theorem enc_dec {i : ℕ} (hi : i < #(vset H)) : enc H (dec H w₀ i) = i := by
  have h1 : dec H w₀ i = ((vset H).equivFin.symm ⟨i, hi⟩ : W) := by rw [dec, dif_pos hi]
  have : (vset H).equivFin ⟨dec H w₀ i, dec_mem w₀ hi⟩ = ⟨i, hi⟩ :=
    (Equiv.apply_eq_iff_eq_symm_apply _).2 (Subtype.ext h1)
  rw [enc, dif_pos (dec_mem w₀ hi), this]

theorem enc_inj {x y : W} (hx : x ∈ vset H) (hy : y ∈ vset H) (h : enc H x = enc H y) : x = y := by
  rw [← dec_enc x hx, ← dec_enc x hy, h]

theorem dec_inj {i j : ℕ} (hi : i < #(vset H)) (hj : j < #(vset H)) (h : dec H w₀ i = dec H w₀ j) :
    i = j := by
  rw [← enc_dec w₀ hi, ← enc_dec w₀ hj, h]

variable (H)

/-- The relabelled expansion input. -/
noncomputable def relabel (part : W → Fin 3) : EInput :=
  ⟨H.image (Sym2.map (enc H)), fun i => part (dec H w₀ i), #(vset H)⟩

variable {H} {w₀} {part : W → Fin 3}

theorem vert_mem {e : Sym2 W} (he : e ∈ H) {x : W} (hx : x ∈ e) : x ∈ vset H :=
  mem_vset.2 ⟨e, he, hx⟩

theorem mk_enc_mem {x y : W} (hx : x ∈ vset H) (hy : y ∈ vset H) :
    s(enc H x, enc H y) ∈ (relabel H w₀ part).G ↔ s(x, y) ∈ H := by
  change s(enc H x, enc H y) ∈ H.image (Sym2.map (enc H)) ↔ _
  constructor
  · intro h
    obtain ⟨e, he, hee⟩ := mem_image.1 h
    induction e using Sym2.ind with
    | _ p q =>
      have hp := vert_mem he (Sym2.mem_mk_left _ _)
      have hq := vert_mem he (Sym2.mem_mk_right _ _)
      rw [Sym2.map_mk, Sym2.eq_iff] at hee
      rcases hee with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rwa [← enc_inj hp hx h1, ← enc_inj hq hy h2]
      · rwa [← enc_inj hp hy h1, ← enc_inj hq hx h2, Sym2.eq_swap]
  · intro h
    exact mem_image.2 ⟨_, h, rfl⟩

theorem mem_relabel_G {f : Sym2 ℕ} :
    f ∈ (relabel H w₀ part).G ↔ ∃ x ∈ vset H, ∃ y ∈ vset H, s(x, y) ∈ H ∧
      f = s(enc H x, enc H y) := by
  change f ∈ H.image (Sym2.map (enc H)) ↔ _
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.1 h
    induction e using Sym2.ind with
    | _ p q =>
      exact ⟨p, vert_mem he (Sym2.mem_mk_left _ _), q, vert_mem he (Sym2.mem_mk_right _ _), he,
        rfl⟩
  · rintro ⟨x, -, y, -, h, rfl⟩
    exact mem_image.2 ⟨_, h, rfl⟩

theorem supp_relabel : supp (relabel H w₀ part).G = (vset H).image (enc H) := by
  ext i
  simp only [mem_supp, mem_image]
  constructor
  · rintro ⟨f, hf, hif⟩
    obtain ⟨x, hx, y, hy, -, rfl⟩ := mem_relabel_G.1 hf
    rcases Sym2.mem_iff.1 hif with rfl | rfl
    · exact ⟨x, hx, rfl⟩
    · exact ⟨y, hy, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨e, he, hxe⟩ := mem_vset.1 hx
    induction e using Sym2.ind with
    | _ p q =>
      have hp := vert_mem he (Sym2.mem_mk_left _ _)
      have hq := vert_mem he (Sym2.mem_mk_right _ _)
      refine ⟨_, (mk_enc_mem (w₀ := w₀) (part := part) hp hq).2 he, ?_⟩
      rcases Sym2.mem_iff.1 hxe with rfl | rfl
      · exact Sym2.mem_mk_left _ _
      · exact Sym2.mem_mk_right _ _

theorem relabel_c {x : W} (hx : x ∈ vset H) : (relabel H w₀ part).c (enc H x) = part x := by
  change part (dec H w₀ (enc H x)) = part x
  rw [dec_enc w₀ hx]

/-- **The image of the relabelled edges under `dec` is `H`.** -/
theorem image_relabel : (relabel H w₀ part).G.image (Sym2.map (dec H w₀)) = H := by
  change (H.image (Sym2.map (enc H))).image (Sym2.map (dec H w₀)) = H
  rw [image_image]
  refine (image_congr fun e he => ?_).trans image_id
  induction e using Sym2.ind with
  | _ p q =>
    simp only [Function.comp_apply, Sym2.map_mk, id]
    rw [dec_enc w₀ (vert_mem he (Sym2.mem_mk_left _ _)),
      dec_enc w₀ (vert_mem he (Sym2.mem_mk_right _ _))]

/-- **A tripartite `K₃`-divisible edge set relabels to a valid expansion input.** -/
theorem relabel_valid (hloop : ∀ e ∈ H, ¬ e.IsDiag) (hcross : ∀ x y, s(x, y) ∈ H → part x ≠ part y)
    (hdiv : ∀ x ∈ vset H,
      #((vset H).filter fun y => s(x, y) ∈ H ∧ part y = part x + 1) =
        #((vset H).filter fun y => s(x, y) ∈ H ∧ part y = part x + 2)) :
    (relabel H w₀ part).Valid where
  loopless := fun f hf h => by
    obtain ⟨x, hx, y, hy, hxy, rfl⟩ := mem_relabel_G.1 hf
    rw [Sym2.mk_isDiag_iff] at h
    exact hloop _ hxy (Sym2.mk_isDiag_iff.2 (enc_inj hx hy h))
  cross := fun i j h => by
    obtain ⟨x, hx, y, hy, hxy, he⟩ := mem_relabel_G.1 h
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [relabel_c hx, relabel_c hy]
      exact hcross x y hxy
    · rw [relabel_c hx, relabel_c hy]
      exact (hcross x y hxy).symm
  lt_β := fun i hi => by
    rw [supp_relabel] at hi
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
    exact enc_lt hx
  divisible := fun i hi => by
    have hi' := hi
    rw [supp_relabel] at hi'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hi'
    have key : ∀ t : Fin 3, (supp (relabel H w₀ part).G).filter
        (fun j => s(enc H x, j) ∈ (relabel H w₀ part).G ∧
          (relabel H w₀ part).c j = (relabel H w₀ part).c (enc H x) + t) =
        ((vset H).filter fun y => s(x, y) ∈ H ∧ part y = part x + t).image (enc H) := by
      intro t
      rw [supp_relabel, filter_image]
      congr 1
      refine filter_congr fun y hy => ?_
      beta_reduce
      rw [mk_enc_mem hx hy, relabel_c hx, relabel_c hy]
    rw [key 1, key 2, card_image_of_injOn (fun a ha b hb h => enc_inj (mem_filter.1 ha).1
      (mem_filter.1 hb).1 h), card_image_of_injOn (fun a ha b hb h => enc_inj
      (mem_filter.1 ha).1 (mem_filter.1 hb).1 h)]
    exact hdiv x hx

end BKLOT
