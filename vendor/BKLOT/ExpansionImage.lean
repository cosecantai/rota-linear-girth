/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ExpansionValid

/-!
# The identification `φ₁` maps `Gin` bijectively onto `Gatt`

Each edge `e` of `G` contributes four edges to `Gin` and four edges to `Gatt` (`e` itself and its
attached triangle), and `φ₁` maps the former onto the latter. Counting then gives that `φ₁` is
injective on the edges of `Gin` (Fact 6.3 of Barber–Kühn–Lo–Osthus–Taylor).
-/

@[expose] public section

open Finset

namespace BKLOT

namespace EInput

variable {J : EInput}

theorem expE_disjoint {e e' : Sym2 ℕ} (hne : e ≠ e') : Disjoint (J.expE e) (J.expE e') := by
  refine disjoint_left.2 fun f hf hf' => hne ?_
  -- every edge of an expansion contains an expansion vertex of that edge
  have key : ∀ {d : Sym2 ℕ}, f ∈ J.expE d → ∃ j, J.u d j ∈ f := by
    intro d hd
    rcases mem_expE.1 hd with rfl | rfl | rfl | rfl
    · exact ⟨_, Sym2.mem_mk_right _ _⟩
    · exact ⟨_, Sym2.mem_mk_left _ _⟩
    · exact ⟨_, Sym2.mem_mk_left _ _⟩
    · exact ⟨_, Sym2.mem_mk_left _ _⟩
  obtain ⟨j, hj⟩ := key hf
  rcases mem_expE.1 hf' with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hj with h | h
  · exact absurd h (κ_ne_u _ _ _).symm
  · exact (u_inj h).1
  · exact (u_inj h).1
  · exact (u_inj h).1
  · exact (u_inj h).1
  · exact (u_inj h).1
  · exact (u_inj h).1
  · exact absurd h (κ_ne_u _ _ _).symm

theorem mem_attE_a {e f : Sym2 ℕ} (hf : f ∈ J.attE e) : ∃ j, J.a e j ∈ f := by
  rcases mem_attE.1 hf with rfl | rfl | rfl
  · exact ⟨_, Sym2.mem_mk_right _ _⟩
  · exact ⟨_, Sym2.mem_mk_right _ _⟩
  · exact ⟨_, Sym2.mem_mk_left _ _⟩

theorem attE_vertex {e f : Sym2 ℕ} (hf : f ∈ J.attE e) {v : ℕ} (hv : v ∈ f) :
    v = lo e ∨ ∃ j, v = J.a e j := by
  rcases mem_attE.1 hf with rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hv with rfl | rfl
  all_goals first | exact Or.inl rfl | exact Or.inr ⟨_, rfl⟩

theorem not_mem_attE_of_lt {e f : Sym2 ℕ} (hf : ∀ v ∈ f, v < J.β) : f ∉ J.attE e := by
  intro h
  obtain ⟨j, hj⟩ := mem_attE_a h
  exact absurd (hf _ hj) (not_lt.2 (a_ge e j))

variable (hJ : J.Valid)
include hJ

theorem lo_ne_hi {e : Sym2 ℕ} (he : e ∈ J.G) : lo e ≠ hi e := by
  intro h
  apply hJ.loopless e he
  rw [← mk_lo_hi e, h]
  exact Sym2.mk_isDiag_iff.2 rfl

theorem chi_ne_third {e : Sym2 ℕ} (he : e ∈ J.G) : J.chi e ≠ third (J.clo e) (J.chi e) :=
  fun h => third_ne_right _ _ (clo_ne_chi hJ he) h.symm

theorem clo_ne_third {e : Sym2 ℕ} (he : e ∈ J.G) : J.clo e ≠ third (J.clo e) (J.chi e) :=
  fun h => third_ne_left _ _ (clo_ne_chi hJ he) h.symm

theorem card_expE {e : Sym2 ℕ} (he : e ∈ J.G) : #(J.expE e) = 4 := by
  have h1 := clo_ne_chi hJ he
  have h2 := chi_ne_third hJ he
  have h3 := clo_ne_third hJ he
  have h4 := lo_ne_hi hJ he
  have uu : ∀ {j j' : Fin 3}, J.u e j = J.u e j' → j = j' := fun h => (u_inj h).2
  have κu : ∀ {x : ℕ} {j : Fin 3}, J.κ x ≠ J.u e j := fun {x j} => κ_ne_u x e j
  have hE34 : s(J.u e (third (J.clo e) (J.chi e)), J.u e (J.clo e)) ≠
      s(J.u e (J.clo e), J.κ (hi e)) := fun h => by
    rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact h3 (uu h5).symm
    · exact κu h5.symm
  have hE2 : s(J.u e (J.chi e), J.u e (third (J.clo e) (J.chi e))) ∉
      ({s(J.u e (third (J.clo e) (J.chi e)), J.u e (J.clo e)),
        s(J.u e (J.clo e), J.κ (hi e))} : Finset (Sym2 ℕ)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact h2 (uu h5)
      · exact h1 (uu h5).symm
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact h1 (uu h5).symm
      · exact κu h5.symm
  have hE1 : s(J.κ (lo e), J.u e (J.chi e)) ∉
      ({s(J.u e (J.chi e), J.u e (third (J.clo e) (J.chi e))),
        s(J.u e (third (J.clo e) (J.chi e)), J.u e (J.clo e)),
        s(J.u e (J.clo e), J.κ (hi e))} : Finset (Sym2 ℕ)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact κu h5
      · exact κu h5
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact κu h5
      · exact κu h5
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact κu h5
      · exact h4 (κ_inj h5)
  unfold expE
  rw [card_insert_of_notMem hE1, card_insert_of_notMem hE2, card_pair hE34]

theorem lo_ne_a {e : Sym2 ℕ} (he : e ∈ J.G) (j : Fin 3) : lo e ≠ J.a e j :=
  fun h => absurd (lo_lt hJ he) (not_lt.2 (h ▸ a_ge e j))

theorem card_attE {e : Sym2 ℕ} (he : e ∈ J.G) : #(J.attE e) = 3 := by
  have h2 := chi_ne_third hJ he
  have la := lo_ne_a hJ he
  have hA23 : s(lo e, J.a e (third (J.clo e) (J.chi e))) ≠
      s(J.a e (J.chi e), J.a e (third (J.clo e) (J.chi e))) := fun h => by
    rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
    · exact la _ h5
    · exact la _ h5
  have hA1 : s(lo e, J.a e (J.chi e)) ∉
      ({s(lo e, J.a e (third (J.clo e) (J.chi e))),
        s(J.a e (J.chi e), J.a e (third (J.clo e) (J.chi e)))} : Finset (Sym2 ℕ)) := by
    simp only [mem_insert, mem_singleton, not_or]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rcases Sym2.eq_iff.1 h with ⟨-, h5⟩ | ⟨h5, -⟩
      · exact h2 (a_inj h5).2
      · exact la _ h5
    · rcases Sym2.eq_iff.1 h with ⟨h5, -⟩ | ⟨h5, -⟩
      · exact la _ h5
      · exact la _ h5
  unfold attE
  rw [card_insert_of_notMem hA1, card_pair hA23]

/-- The image of the expansion of one edge is the edge with its attached triangle. -/
theorem image_expE {e : Sym2 ℕ} (he : e ∈ J.G) :
    (J.expE e).image (Sym2.map J.φ₁) = insert e (J.attE e) := by
  have hchi : J.chi e ≠ J.clo e := (clo_ne_chi hJ he).symm
  have ht : third (J.clo e) (J.chi e) ≠ J.clo e := (clo_ne_third hJ he).symm
  unfold expE attE
  simp only [image_insert, image_singleton, Sym2.map_mk, φ₁_κ, φ₁_u, if_neg hchi, if_neg ht,
    ↓reduceIte, mk_lo_hi]
  ext f
  simp only [mem_insert, mem_singleton]
  constructor
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact Or.inl rfl
  · rintro (rfl | rfl | rfl | rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inl rfl
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact Or.inr (Or.inl rfl)

theorem card_Gin : #J.Gin = 4 * #J.G := by
  rw [Gin, card_biUnion (fun e _ e' _ hne => expE_disjoint hne), sum_congr rfl
    fun e he => card_expE hJ he, sum_const, smul_eq_mul, mul_comm]

theorem G_lt {f : Sym2 ℕ} (hf : f ∈ J.G) : ∀ v ∈ f, v < J.β :=
  fun v hv => hJ.lt_β v (mem_supp.2 ⟨f, hf, hv⟩)

theorem insert_attE_disjoint {e e' : Sym2 ℕ} (he : e ∈ J.G) (he' : e' ∈ J.G) (hne : e ≠ e') :
    Disjoint (insert e (J.attE e)) (insert e' (J.attE e')) := by
  refine disjoint_left.2 fun f hf hf' => hne ?_
  rcases mem_insert.1 hf with rfl | hf <;> rcases mem_insert.1 hf' with rfl | hf'
  · rfl
  · exact absurd hf' (not_mem_attE_of_lt (G_lt hJ he))
  · exact absurd hf (not_mem_attE_of_lt (G_lt hJ he'))
  · obtain ⟨j, hj⟩ := mem_attE_a hf
    rcases attE_vertex hf' hj with h | ⟨j', h⟩
    · exact absurd (h ▸ lo_lt hJ he') (not_lt.2 (a_ge e j))
    · exact (a_inj h).1

/-- The image of `Gin` under `φ₁`, edge by edge. -/
theorem image_Gin : J.Gin.image (Sym2.map J.φ₁) = J.G.biUnion fun e => insert e (J.attE e) := by
  rw [Gin, biUnion_image]
  exact biUnion_congr rfl fun e he => image_expE hJ he

theorem biUnion_insert_attE : (J.G.biUnion fun e => insert e (J.attE e)) = J.Gatt := by
  ext f
  simp only [mem_biUnion, mem_insert, Gatt, Att, mem_union]
  constructor
  · rintro ⟨e, he, rfl | hf⟩
    · exact Or.inl he
    · exact Or.inr ⟨e, he, hf⟩
  · rintro (hf | ⟨e, he, hf⟩)
    · exact ⟨f, hf, Or.inl rfl⟩
    · exact ⟨e, he, Or.inr hf⟩

theorem image_Gin_eq_Gatt : J.Gin.image (Sym2.map J.φ₁) = J.Gatt := by
  rw [image_Gin hJ, biUnion_insert_attE hJ]

theorem card_biUnion_insert_attE : #(J.G.biUnion fun e => insert e (J.attE e)) = 4 * #J.G := by
  rw [card_biUnion (fun e he e' he' hne => insert_attE_disjoint hJ he he' hne),
    sum_congr rfl fun e he => by
      rw [card_insert_of_notMem (not_mem_attE_of_lt (G_lt hJ he)), card_attE hJ he],
    sum_const, smul_eq_mul, mul_comm]

/-- **`φ₁` is injective on the edges of `Gin`.** -/
theorem map_injOn : Set.InjOn (Sym2.map J.φ₁) J.Gin := by
  refine card_image_iff.1 ?_
  rw [image_Gin hJ, card_biUnion_insert_attE hJ, card_Gin hJ]

end EInput

end BKLOT
