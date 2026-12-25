/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Absorber

/-!
# The absorber has back-degeneracy at most `4`

Each piece of the absorber *owns* a range of vertices: the larger end of each of its edges lies in
that range. The ranges of the pieces are disjoint, so a vertex has smaller neighbours in at most
one piece, and the back-degeneracy of the union is the largest among the pieces:

* the transformers `T₁`, `T₂` have back-degeneracy `4` (`TInput.natDegen_four`);
* a vertex of `Gin` (an expansion vertex `u e j`) has its smaller neighbours in the path `expE e`;
* an attached vertex `a e j` has its smaller neighbours in the triangle `attE e`;
* a vertex of `M_h` has its smaller neighbours in one block, and a triangle vertex in one triangle.
-/

@[expose] public section

open Finset

namespace BKLOT

/-- Every edge of `P` has its larger end in `R`. -/
def Owns (R : ℕ → Prop) (P : Finset (Sym2 ℕ)) : Prop := ∀ u v, u < v → s(u, v) ∈ P → R v

theorem Owns.union {R S : ℕ → Prop} {P Q : Finset (Sym2 ℕ)} (hP : Owns R P) (hQ : Owns S Q) :
    Owns (fun v => R v ∨ S v) (P ∪ Q) := fun u v huv h =>
  (mem_union.1 h).elim (fun h => Or.inl (hP u v huv h)) (fun h => Or.inr (hQ u v huv h))

theorem owns_of_touches {B : ℕ} {P : Finset (Sym2 ℕ)} (hB : Touches B P) :
    Owns (fun v => B ≤ v) P := fun u v huv h => by
  obtain ⟨w, hw, hbw⟩ := hB _ h
  rcases Sym2.mem_iff.1 hw with rfl | rfl <;> omega

theorem owns_of_range {B C : ℕ} {P : Finset (Sym2 ℕ)} (hB : Touches B P) (hC : Below C P) :
    Owns (fun v => B ≤ v ∧ v < C) P := fun u v huv h =>
  ⟨owns_of_touches hB u v huv h, hC _ h v (Sym2.mem_mk_right _ _)⟩

theorem backNbrs_union (P Q : Finset (Sym2 ℕ)) (v : ℕ) :
    backNbrs (P ∪ Q) v = backNbrs P v ∪ backNbrs Q v := by
  ext u
  simp only [mem_backNbrs, mem_union]
  tauto

theorem backNbrs_eq_empty {R : ℕ → Prop} {P : Finset (Sym2 ℕ)} (hP : Owns R P) {v : ℕ}
    (hv : ¬ R v) : backNbrs P v = ∅ :=
  eq_empty_of_forall_notMem fun u hu => hv (hP u v (mem_backNbrs.1 hu).1 (mem_backNbrs.1 hu).2)

/-- The union of two pieces owning disjoint ranges has the larger back-degeneracy. -/
theorem natDegen_union {d : ℕ} {R S : ℕ → Prop} {P Q : Finset (Sym2 ℕ)} (hP : NatDegen d P)
    (hQ : NatDegen d Q) (hR : Owns R P) (hS : Owns S Q) (hRS : ∀ v, R v → S v → False) :
    NatDegen d (P ∪ Q) := by
  intro v
  rw [backNbrs_union]
  by_cases hv : R v
  · rw [backNbrs_eq_empty hS (fun h => hRS v hv h), union_empty]
    exact hP v
  · rw [backNbrs_eq_empty hR hv, empty_union]
    exact hQ v

theorem card_backNbrs_le {P E : Finset (Sym2 ℕ)} {v : ℕ}
    (h : ∀ u, u < v → s(u, v) ∈ P → s(u, v) ∈ E) : #(backNbrs P v) ≤ #E := by
  refine card_le_card_of_injOn (fun u => s(u, v)) ?_ ?_
  · intro u hu
    exact h u (mem_backNbrs.1 hu).1 (mem_backNbrs.1 hu).2
  · intro u _ u' _ huu
    exact Sym2.congr_left.1 huu

namespace EInput

theorem lo_le_hi (e : Sym2 ℕ) : lo e ≤ hi e := by
  induction e using Sym2.ind with
  | _ x y => rw [lo_mk, hi_mk]; exact min_le_max

theorem hi_le_slot (e : Sym2 ℕ) (j : Fin 3) : hi e ≤ slot e j := by
  unfold slot
  refine le_trans ?_ (Nat.left_le_pair _ _)
  induction e using Sym2.ind with
  | _ x y => rw [pairCode_mk, hi_mk]; exact Nat.right_le_pair _ _

variable {J : EInput}

theorem κ_hi_lt_u (e : Sym2 ℕ) (j : Fin 3) : J.κ (hi e) < J.u e j := by
  have := hi_le_slot e j
  unfold κ u
  omega

theorem κ_lo_lt_u (e : Sym2 ℕ) (j : Fin 3) : J.κ (lo e) < J.u e j := by
  have := hi_le_slot e j
  have := lo_le_hi e
  unfold κ u
  omega

theorem expE_vertex {e f : Sym2 ℕ} (hf : f ∈ J.expE e) {v : ℕ} (hv : v ∈ f) :
    v = J.κ (lo e) ∨ v = J.κ (hi e) ∨ ∃ j, v = J.u e j := by
  rcases mem_expE.1 hf with rfl | rfl | rfl | rfl <;> rcases Sym2.mem_iff.1 hv with rfl | rfl
  all_goals first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr ⟨_, rfl⟩)

section Pieces

variable (hJ : J.Valid)
include hJ

omit hJ in
theorem natDegen_Gin : NatDegen 4 J.Gin := by
  intro v
  by_cases hv : ∃ e ∈ J.G, ∃ j, v = J.u e j
  · obtain ⟨e, -, j, rfl⟩ := hv
    refine (card_backNbrs_le (E := J.expE e) fun w _ hw => ?_).trans
      (by unfold expE; exact card_le_four)
    obtain ⟨e', -, hfe⟩ := mem_Gin.1 hw
    rcases expE_vertex hfe (Sym2.mem_mk_right _ _) with h | h | ⟨j', h⟩
    · exact absurd h.symm (κ_ne_u _ _ _)
    · exact absurd h.symm (κ_ne_u _ _ _)
    · obtain ⟨rfl, -⟩ := u_inj h
      exact hfe
  · refine (card_backNbrs_le (E := ∅) fun w hw h => ?_).trans (by simp)
    exfalso
    obtain ⟨e, he, hfe⟩ := mem_Gin.1 h
    have hv' : ∀ j, v ≠ J.u e j := fun j h' => hv ⟨e, he, j, h'⟩
    rcases mem_expE.1 hfe with h | h | h | h <;> rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals first
      | exact hv' _ h2
      | (rw [h1, h2] at hw; exact absurd hw (not_lt.2 (κ_lo_lt_u _ _).le))
      | (rw [h1, h2] at hw; exact absurd hw (not_lt.2 (κ_hi_lt_u _ _).le))

theorem natDegen_Att : NatDegen 4 J.Att := by
  intro v
  by_cases hv : ∃ e ∈ J.G, ∃ j, v = J.a e j
  · obtain ⟨e, -, j, rfl⟩ := hv
    refine (card_backNbrs_le (E := J.attE e) fun w _ hw => ?_).trans
      (by unfold attE; exact card_le_three.trans (by norm_num))
    obtain ⟨e', he', hfe⟩ := mem_biUnion.1 hw
    rcases attE_vertex hfe (Sym2.mem_mk_right _ _) with h | ⟨j', h⟩
    · exact absurd (by rw [h]; exact lo_lt hJ he') (not_lt.2 (a_ge e j))
    · obtain ⟨rfl, -⟩ := a_inj h
      exact hfe
  · refine (card_backNbrs_le (E := ∅) fun w hw h => ?_).trans (by simp)
    exfalso
    obtain ⟨e, he, hfe⟩ := mem_biUnion.1 h
    rcases attE_vertex hfe (Sym2.mem_mk_right _ _) with h1 | ⟨j, h1⟩
    · rcases attE_vertex hfe (Sym2.mem_mk_left _ _) with h2 | ⟨j, h2⟩
      · omega
      · rw [h1, h2] at hw
        exact absurd hw (not_lt.2 ((lo_lt hJ he).le.trans (a_ge _ _)))
    · exact hv ⟨e, he, j, h1⟩

end Pieces

section TG

variable {M : MData} {idx : Sym2 ℕ → ℕ} (hJ : J.Valid) (hM : J.MValid M idx)
include hJ hM

theorem owns_Gin : Owns (fun v => J.β ≤ v ∧ v < J.bnd ∧ ∀ e j, v ≠ J.a e j) J.Gin :=
  fun _ v _ hf => by
    obtain ⟨h1, h2⟩ := Gin_vertex hJ hM hf (Sym2.mem_mk_right _ _)
    exact ⟨h1, supp_Gin_lt hJ (mem_supp.2 ⟨_, hf, Sym2.mem_mk_right _ _⟩), h2⟩

omit hM in
theorem owns_Att : Owns (fun v => J.β ≤ v ∧ v < J.bnd ∧ ∃ e j, v = J.a e j) J.Att :=
  fun u v huv hf => by
    obtain ⟨e, he, hfe⟩ := mem_biUnion.1 hf
    rcases attE_vertex hfe (Sym2.mem_mk_right _ _) with h1 | ⟨j, h1⟩
    · exfalso
      rcases attE_vertex hfe (Sym2.mem_mk_left _ _) with h2 | ⟨j, h2⟩
      · omega
      · rw [h1, h2] at huv
        exact absurd huv (not_lt.2 ((lo_lt hJ he).le.trans (a_ge _ _)))
    · subst h1
      exact ⟨a_ge e j, a_lt (pairCode_lt_G hJ he) j, e, j, rfl⟩

/-- **The `(G, M_h)`-transformer has back-degeneracy at most `4`.** -/
theorem natDegen_TG : NatDegen 4 (J.TG M idx) := by
  have o1 : Owns (fun v => J.bnd ≤ v ∧ v < J.b₂) J.T₁ :=
    owns_of_range (fun f hf => T₁_fresh hJ hM hf) (fun f hf v hv => T₁_lt hJ hM hf hv)
  have o2 : Owns (fun v => J.b₂ ≤ v) (J.T₂ M idx) :=
    owns_of_touches (fun f hf => T₂_fresh hJ hM hf)
  have d1 : NatDegen 4 J.T₁ := TInput.natDegen_four (I₁_valid hJ)
  have d2 : NatDegen 4 (J.T₂ M idx) := TInput.natDegen_four (I₂_valid hJ hM)
  have bb := bnd_le_b₂ hJ hM
  unfold TG
  refine natDegen_union (natDegen_union (natDegen_union d1 d2 o1 o2 ?_) natDegen_Gin
    (o1.union o2) (owns_Gin hJ hM) ?_) (natDegen_Att hJ) ((o1.union o2).union (owns_Gin hJ hM))
    (owns_Att hJ) ?_
  · intro v h1 h2
    omega
  · rintro v (h | h) ⟨h1, h2, -⟩ <;> omega
  · rintro v ((h | h) | ⟨-, -, h⟩) ⟨-, h2, e, j, rfl⟩
    · omega
    · omega
    · exact h e j rfl

end TG

theorem MA_mv_lt_wv (i t : Fin 3) (k : ℕ) (j : Fin 3) : J.MA.mv i < J.MA.wv t k j := by
  change 3 * J.β + (i : ℕ) < 3 * (J.β + 1 + 3 * k + t) + j
  have := i.isLt
  omega

theorem natDegen_KA : NatDegen 4 J.KA := by
  intro v
  by_cases hv : ∃ k < J.hA, ∃ i, v = J.kv k i
  · obtain ⟨k, -, i, rfl⟩ := hv
    refine (card_backNbrs_le (E := triEdges (J.tri k)) fun w _ hw => ?_).trans
      (by rw [card_triEdges (J.card_tri k)]; norm_num)
    obtain ⟨k', -, i', j', hij, h⟩ := J.mem_KA.1 hw
    have hk : k' = k := by
      rcases Sym2.eq_iff.1 h with ⟨-, h2⟩ | ⟨-, h2⟩ <;> exact (J.kv_inj h2).1.symm
    subst hk
    rw [h, mem_triEdges]
    refine ⟨fun x hx => ?_, fun hd => hij (J.kv_inj (Sym2.mk_isDiag_iff.1 hd)).2⟩
    rcases Sym2.mem_iff.1 hx with rfl | rfl <;> exact J.mem_tri.2 ⟨_, rfl⟩
  · refine (card_backNbrs_le (E := ∅) fun w hw h => ?_).trans (by simp)
    exfalso
    obtain ⟨k, hk, i, j, -, h⟩ := J.mem_KA.1 h
    rcases Sym2.eq_iff.1 h with ⟨-, h2⟩ | ⟨-, h2⟩
    · exact hv ⟨k, hk, j, h2⟩
    · exact hv ⟨k, hk, i, h2⟩

variable (hJ : J.Valid) {idx : Sym2 ℕ → ℕ} (hM : J.JH.MValid J.MA idx)
include hJ hM

theorem natDegen_Mh : NatDegen 4 J.MA.Mh := by
  have hJH := JH_valid hJ
  intro v
  by_cases hv : ∃ t k j, k < J.hA ∧ v = J.MA.wv t k j
  · obtain ⟨t, k, j, hk, rfl⟩ := hv
    refine (card_backNbrs_le (E := J.MA.Mblock t k) fun w _ hw => ?_).trans
      (by unfold MData.Mblock; exact card_le_four)
    simp only [MData.Mh, mem_biUnion, mem_univ, true_and, mem_range] at hw
    obtain ⟨t', k', hk', hf⟩ := hw
    rcases Mblock_vertex hJH hM hf (Sym2.mem_mk_right _ _) with ⟨i, h⟩ | ⟨j', h⟩
    · exact absurd h.symm (hM.mv_ne_wv _ _ _ _ hk)
    · obtain ⟨rfl, rfl, -⟩ := hM.wv_inj _ _ _ _ _ _ hk hk' h
      exact hf
  · refine (card_backNbrs_le (E := ∅) fun w hw h => ?_).trans (by simp)
    exfalso
    simp only [MData.Mh, mem_biUnion, mem_univ, true_and, mem_range] at h
    obtain ⟨t, k, hk, hf⟩ := h
    simp only [MData.Mblock, mem_insert, mem_singleton] at hf
    rcases hf with h | h | h | h <;> rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals first
      | exact hv ⟨_, _, _, hk, h2⟩
      | (rw [h1, h2] at hw; exact absurd hw (not_lt.2 (MA_mv_lt_wv _ _ _ _).le))

theorem touches_Mh3 : Touches (3 * J.β) J.MA.Mh := by
  intro f hf
  refine ⟨lo f, lo_mem f, ?_⟩
  simp only [MData.Mh, mem_biUnion, mem_univ, true_and, mem_range] at hf
  obtain ⟨t, k, hk, hf⟩ := hf
  rcases Mblock_vertex (JH_valid hJ) hM hf (lo_mem f) with ⟨i, h⟩ | ⟨j, h⟩ <;> rw [h]
  · change 3 * J.β ≤ 3 * J.β + i; omega
  · change 3 * J.β ≤ 3 * (J.β + 1 + 3 * k + t) + j; omega

/-- Every edge of the absorber has a vertex outside `H` (at least `β`). -/
theorem touches_absorber : Touches J.β (J.absorber idx) := by
  have hJH := JH_valid hJ
  have hMK := JK_mvalid hM
  unfold absorber
  exact (((touches_TG hJH hM).anti J.β_le_JHβ).union' ((touches_TG J.JK_valid hMK).anti
    (J.β_le_JHβ.trans (J.JHβ_le_top.trans J.top_le_JKβ)))).union' (touches_Mh hJ hM) |>.union'
    (J.touches_KA.anti (J.β_le_JHβ.trans J.JHβ_le_top))

/-- **The absorber has back-degeneracy at most `4`.** -/
theorem natDegen_absorber : NatDegen 4 (J.absorber idx) := by
  have hJH := JH_valid hJ
  have hMK := JK_mvalid hM
  have oH : Owns (fun v => J.JH.β ≤ v ∧ v < J.top) (J.JH.TG J.MA idx) :=
    owns_of_range (touches_TG hJH hM) (by unfold top; exact below_TG hJH hM)
  have oK : Owns (fun v => J.JK.β ≤ v) (J.JK.TG J.MA J.idxK) :=
    owns_of_touches (touches_TG J.JK_valid hMK)
  have oM : Owns (fun v => 3 * J.β ≤ v ∧ v < J.JH.β) J.MA.Mh :=
    owns_of_range (touches_Mh3 hJ hM) (below_Mh hJH hM)
  have oA : Owns (fun v => J.top ≤ v ∧ v < J.JK.β) J.KA := owns_of_range J.touches_KA J.below_KA
  have h1 := J.JHβ_le_top
  have h2 := J.top_le_JKβ
  unfold absorber
  refine natDegen_union (natDegen_union (natDegen_union (natDegen_TG hJH hM)
    (natDegen_TG J.JK_valid hMK) oH oK ?_) (natDegen_Mh hJ hM) (oH.union oK) oM ?_)
    J.natDegen_KA ((oH.union oK).union oM) oA ?_
  · intro v ha hb
    omega
  · rintro v (h | h) hb <;> omega
  · rintro v ((h | h) | h) hb <;> omega

end EInput

end BKLOT
