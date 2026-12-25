/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ExpansionI1

/-!
# Divisibility of the expansion

Each expansion vertex `u e j` has exactly two neighbours in `Gin`, in the two classes other than
`j`; the copy `κ v` has, in each class, as many neighbours as `v` has in `G`. Hence `Gin` is
`K₃`-divisible whenever `G` is.
-/

@[expose] public section

open Finset

namespace BKLOT

theorem fin3_other {a b c i : Fin 3} (hb : b ≠ a) (hc : c ≠ a) (hbc : b ≠ c) (hi : i ≠ a) :
    i = b ∨ i = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases i <;> simp_all

theorem fin3_cases_third {a b j : Fin 3} (hab : a ≠ b) : j = a ∨ j = b ∨ j = third a b := by
  unfold third
  revert a b j; decide

namespace EInput

variable {J : EInput} (hJ : J.Valid)
include hJ

theorem u_only {e : Sym2 ℕ} (he : e ∈ J.G) {j : Fin 3} {f : Sym2 ℕ} (hf : f ∈ J.Gin)
    (hu : J.u e j ∈ f) : f ∈ J.expE e := by
  obtain ⟨e', -, hfe'⟩ := mem_Gin.1 hf
  suffices e' = e by rwa [this] at hfe'
  rcases mem_expE.1 hfe' with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hu with h | h
  all_goals first
    | exact absurd h (κ_ne_u _ _ _).symm
    | exact (u_inj h).1.symm

theorem mem_Gin_u_iff {e : Sym2 ℕ} (he : e ∈ J.G) {j : Fin 3} {y : ℕ} :
    s(J.u e j, y) ∈ J.Gin ↔ s(J.u e j, y) ∈ J.expE e :=
  ⟨fun h => u_only hJ he h (Sym2.mem_mk_left _ _), fun h => mem_Gin.2 ⟨e, he, h⟩⟩

theorem card_nb_of_pair {x p q : ℕ} (hN : ∀ y, s(x, y) ∈ J.Gin ↔ y = p ∨ y = q)
    (hp : J.ccls p ≠ J.ccls x) (hq : J.ccls q ≠ J.ccls x) (hpq : J.ccls p ≠ J.ccls q)
    {i : Fin 3} (hi : i ≠ J.ccls x) : #(J.I₁.nb x i) = 1 := by
  have hset : J.I₁.nb x i = ({p, q} : Finset ℕ).filter fun y => J.ccls y = i := by
    ext y
    change y ∈ (supp J.Gin).filter (fun y => s(x, y) ∈ J.Gin ∧ J.ccls y = i) ↔
      y ∈ ({p, q} : Finset ℕ).filter fun y => J.ccls y = i
    simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨-, hy, hc⟩
      exact ⟨(hN y).1 hy, hc⟩
    · rintro ⟨hy, hc⟩
      exact ⟨mem_supp.2 ⟨_, (hN y).2 hy, Sym2.mem_mk_right _ _⟩, (hN y).2 hy, hc⟩
  rw [hset]
  rcases fin3_other hp hq hpq hi with h | h
  · rw [filter_insert, if_pos h.symm, filter_singleton, if_neg (fun h' => hpq (h ▸ h').symm)]
    simp
  · rw [filter_insert, if_neg (fun h' => hpq (h ▸ h')), filter_singleton, if_pos h.symm]
    simp

theorem nbrs_chi {e : Sym2 ℕ} (he : e ∈ J.G) (y : ℕ) :
    s(J.u e (J.chi e), y) ∈ J.Gin ↔
      y = J.κ (lo e) ∨ y = J.u e (third (J.clo e) (J.chi e)) := by
  have hA := clo_ne_chi hJ he
  have hB := chi_ne_third hJ he
  have hC := clo_ne_third hJ he
  rw [mem_Gin_u_iff hJ he, mem_expE]
  constructor
  · rintro (h | h | h | h) <;> rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    all_goals first
      | exact Or.inl hb | exact Or.inr hb
      | exact absurd ha (κ_ne_u _ _ _).symm
      | exact absurd (u_inj ha).2 hA | exact absurd (u_inj ha).2 hA.symm
      | exact absurd (u_inj ha).2 hB | exact absurd (u_inj ha).2 hB.symm
      | exact absurd (u_inj ha).2 hC | exact absurd (u_inj ha).2 hC.symm
  · rintro (rfl | rfl)
    · exact Or.inl Sym2.eq_swap
    · exact Or.inr (Or.inl rfl)

theorem nbrs_third {e : Sym2 ℕ} (he : e ∈ J.G) (y : ℕ) :
    s(J.u e (third (J.clo e) (J.chi e)), y) ∈ J.Gin ↔
      y = J.u e (J.chi e) ∨ y = J.u e (J.clo e) := by
  have hA := clo_ne_chi hJ he
  have hB := chi_ne_third hJ he
  have hC := clo_ne_third hJ he
  rw [mem_Gin_u_iff hJ he, mem_expE]
  constructor
  · rintro (h | h | h | h) <;> rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    all_goals first
      | exact Or.inl hb | exact Or.inr hb
      | exact absurd ha (κ_ne_u _ _ _).symm
      | exact absurd (u_inj ha).2 hA | exact absurd (u_inj ha).2 hA.symm
      | exact absurd (u_inj ha).2 hB | exact absurd (u_inj ha).2 hB.symm
      | exact absurd (u_inj ha).2 hC | exact absurd (u_inj ha).2 hC.symm
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr (Or.inl rfl))

theorem nbrs_clo {e : Sym2 ℕ} (he : e ∈ J.G) (y : ℕ) :
    s(J.u e (J.clo e), y) ∈ J.Gin ↔
      y = J.u e (third (J.clo e) (J.chi e)) ∨ y = J.κ (hi e) := by
  have hA := clo_ne_chi hJ he
  have hB := chi_ne_third hJ he
  have hC := clo_ne_third hJ he
  rw [mem_Gin_u_iff hJ he, mem_expE]
  constructor
  · rintro (h | h | h | h) <;> rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    all_goals first
      | exact Or.inl hb | exact Or.inr hb
      | exact absurd ha (κ_ne_u _ _ _).symm
      | exact absurd (u_inj ha).2 hA | exact absurd (u_inj ha).2 hA.symm
      | exact absurd (u_inj ha).2 hB | exact absurd (u_inj ha).2 hB.symm
      | exact absurd (u_inj ha).2 hC | exact absurd (u_inj ha).2 hC.symm
  · rintro (rfl | rfl)
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact Or.inr (Or.inr (Or.inr rfl))

theorem lo_hi_of_lt {v w : ℕ} (h : v < w) : lo s(v, w) = v ∧ hi s(v, w) = w := by
  simp [lo_mk, hi_mk, min_eq_left h.le, max_eq_right h.le]

theorem lo_hi_of_gt {v w : ℕ} (h : w < v) : lo s(v, w) = w ∧ hi s(v, w) = v := by
  simp [lo_mk, hi_mk, min_eq_right h.le, max_eq_left h.le]

theorem nbrs_κ (v y : ℕ) :
    s(J.κ v, y) ∈ J.Gin ↔ ∃ w, s(v, w) ∈ J.G ∧ y = J.u s(v, w) (J.c w) := by
  constructor
  · intro h
    obtain ⟨e, he, hfe⟩ := mem_Gin.1 h
    rcases mem_expE.1 hfe with h | h | h | h <;> rcases Sym2.eq_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [κ_inj ha]
      refine ⟨hi e, by rw [mk_lo_hi]; exact he, ?_⟩
      rw [mk_lo_hi, hb]; rfl
    · exact absurd ha (κ_ne_u _ _ _)
    · exact absurd ha (κ_ne_u _ _ _)
    · exact absurd ha (κ_ne_u _ _ _)
    · exact absurd ha (κ_ne_u _ _ _)
    · exact absurd ha (κ_ne_u _ _ _)
    · exact absurd ha (κ_ne_u _ _ _)
    · rw [κ_inj ha]
      refine ⟨lo e, by rw [Sym2.eq_swap, mk_lo_hi]; exact he, ?_⟩
      rw [Sym2.eq_swap, mk_lo_hi, hb]; rfl
  · rintro ⟨w, hvw, rfl⟩
    have hne : v ≠ w := fun h => hJ.loopless _ hvw (by rw [h]; exact Sym2.mk_isDiag_iff.2 rfl)
    refine mem_Gin.2 ⟨_, hvw, mem_expE.2 ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨h1, h2⟩ := lo_hi_of_lt hJ hlt
      refine Or.inl ?_
      simp only [chi, h1, h2]
    · obtain ⟨h1, h2⟩ := lo_hi_of_gt hJ hgt
      refine Or.inr (Or.inr (Or.inr ?_))
      simp only [clo, h1, h2]
      exact Sym2.eq_swap

theorem nb_κ (v : ℕ) (i : Fin 3) : J.I₁.nb (J.κ v) i =
    ((supp J.G).filter fun w => s(v, w) ∈ J.G ∧ J.c w = i).image fun w => J.u s(v, w) i := by
  ext y
  change y ∈ (supp J.Gin).filter (fun y => s(J.κ v, y) ∈ J.Gin ∧ J.ccls y = i) ↔ _
  simp only [mem_filter, mem_image]
  constructor
  · rintro ⟨-, hy, hc⟩
    obtain ⟨w, hvw, rfl⟩ := (nbrs_κ hJ v y).1 hy
    rw [ccls_u] at hc
    exact ⟨w, ⟨mem_supp.2 ⟨_, hvw, Sym2.mem_mk_right _ _⟩, hvw, hc⟩, by rw [hc]⟩
  · rintro ⟨w, ⟨-, hvw, hc⟩, rfl⟩
    have hy : s(J.κ v, J.u s(v, w) i) ∈ J.Gin := (nbrs_κ hJ v _).2 ⟨w, hvw, by rw [hc]⟩
    exact ⟨mem_supp.2 ⟨_, hy, Sym2.mem_mk_right _ _⟩, hy, ccls_u _ _⟩

theorem card_nb_κ (v : ℕ) (i : Fin 3) : #(J.I₁.nb (J.κ v) i) =
    #((supp J.G).filter fun w => s(v, w) ∈ J.G ∧ J.c w = i) := by
  rw [nb_κ hJ]
  refine card_image_of_injOn fun w _ w' _ h => ?_
  exact Sym2.congr_right.1 (u_inj h).1

/-- **`Gin` is `K₃`-divisible.** -/
theorem I₁_divisible {x : ℕ} (hx : x ∈ supp J.Gin) :
    #(J.I₁.nb x (J.ccls x + 1)) = #(J.I₁.nb x (J.ccls x + 2)) := by
  obtain ⟨e, he, rfl | rfl | ⟨j, rfl⟩⟩ := mem_supp_Gin hx
  · rw [card_nb_κ hJ, card_nb_κ hJ, ccls_κ]
    exact hJ.divisible _ (mem_supp.2 ⟨e, he, lo_mem e⟩)
  · rw [card_nb_κ hJ, card_nb_κ hJ, ccls_κ]
    exact hJ.divisible _ (mem_supp.2 ⟨e, he, hi_mem e⟩)
  · have hA := clo_ne_chi hJ he
    have hB := chi_ne_third hJ he
    have hC := clo_ne_third hJ he
    have h1 : ∀ k : Fin 3, k + 1 ≠ k := by decide
    have h2 : ∀ k : Fin 3, k + 2 ≠ k := by decide
    rcases fin3_cases_third (j := j) hA with rfl | rfl | rfl
    · have hN := nbrs_clo hJ he
      have hp : J.ccls (J.u e (third (J.clo e) (J.chi e))) ≠ J.ccls (J.u e (J.clo e)) := by
        rw [ccls_u, ccls_u]; exact hC.symm
      have hq : J.ccls (J.κ (hi e)) ≠ J.ccls (J.u e (J.clo e)) := by
        rw [ccls_κ, ccls_u]; exact hA.symm
      have hpq : J.ccls (J.u e (third (J.clo e) (J.chi e))) ≠ J.ccls (J.κ (hi e)) := by
        rw [ccls_u, ccls_κ]; exact hB.symm
      rw [card_nb_of_pair hJ hN hp hq hpq (h1 _), card_nb_of_pair hJ hN hp hq hpq (h2 _)]
    · have hN := nbrs_chi hJ he
      have hp : J.ccls (J.κ (lo e)) ≠ J.ccls (J.u e (J.chi e)) := by
        rw [ccls_κ, ccls_u]; exact hA
      have hq : J.ccls (J.u e (third (J.clo e) (J.chi e))) ≠ J.ccls (J.u e (J.chi e)) := by
        rw [ccls_u, ccls_u]; exact hB.symm
      have hpq : J.ccls (J.κ (lo e)) ≠ J.ccls (J.u e (third (J.clo e) (J.chi e))) := by
        rw [ccls_κ, ccls_u]; exact hC
      rw [card_nb_of_pair hJ hN hp hq hpq (h1 _), card_nb_of_pair hJ hN hp hq hpq (h2 _)]
    · have hN := nbrs_third hJ he
      have hp : J.ccls (J.u e (J.chi e)) ≠ J.ccls (J.u e (third (J.clo e) (J.chi e))) := by
        rw [ccls_u, ccls_u]; exact hB
      have hq : J.ccls (J.u e (J.clo e)) ≠ J.ccls (J.u e (third (J.clo e) (J.chi e))) := by
        rw [ccls_u, ccls_u]; exact hC
      have hpq : J.ccls (J.u e (J.chi e)) ≠ J.ccls (J.u e (J.clo e)) := by
        rw [ccls_u, ccls_u]; exact hA.symm
      rw [card_nb_of_pair hJ hN hp hq hpq (h1 _), card_nb_of_pair hJ hN hp hq hpq (h2 _)]

/-- **The first transformer input is valid**: `Gin` with `φ₁` onto `Gatt`. -/
theorem I₁_valid : J.I₁.Valid where
  loopless := fun e he => Gin_loopless hJ he
  cross := fun x y h => Gin_cross hJ h rfl
  divisible := fun x hx => I₁_divisible hJ hx
  map_loopless := fun e he => map_loopless hJ he
  map_inj := map_injOn hJ
  φ_ne := fun x hx y hy => φ₁_ne hJ hx hy
  φ_cls := fun x hx => φ₁_cls hJ hx
  lt_b := fun x hx => supp_Gin_lt hJ hx
  φ_lt_b := fun x hx => φ₁_lt_bnd hJ hx

/-- The image of the first transformer input is the attachment. -/
theorem I₁_H' : J.I₁.toTData.H' J.I₁.H = J.Gatt := image_Gin_eq_Gatt hJ

end EInput

end BKLOT
