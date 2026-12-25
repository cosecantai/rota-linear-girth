/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.TransformerData

/-!
# The concrete transformer data are valid

For a valid input (`TInput.Valid`: `H` is a `K₃`-divisible tripartite edge set and `φ` identifies
vertices), the data `TInput.toTData` satisfy `TData.Valid`, so the edge set `TData.T` is an
`(H, φ(H))`-transformer (`TData.hasTriDecomp_T_union`, `TData.hasTriDecomp_T_union'`).
-/

@[expose] public section

open Finset

namespace BKLOT

/-! ### Enumerations of finite sets of naturals -/

theorem enum_mem {T : Finset ℕ} {j : ℕ} (hj : j < #T) :
    (if h : j < #T then (T.equivFin.symm ⟨j, h⟩ : ℕ) else 0) ∈ T := by
  rw [dif_pos hj]
  exact (T.equivFin.symm _).2

theorem enum_inj {T : Finset ℕ} {j j' : ℕ} (hj : j < #T) (hj' : j' < #T)
    (h : (if h : j < #T then (T.equivFin.symm ⟨j, h⟩ : ℕ) else 0) =
      (if h : j' < #T then (T.equivFin.symm ⟨j', h⟩ : ℕ) else 0)) : j = j' := by
  rw [dif_pos hj, dif_pos hj'] at h
  have := T.equivFin.symm.injective (Subtype.ext h)
  simpa using congrArg Fin.val this

theorem enum_surj {T : Finset ℕ} {y : ℕ} (hy : y ∈ T) :
    ∃ j, ∃ hj : j < #T, (if h : j < #T then (T.equivFin.symm ⟨j, h⟩ : ℕ) else 0) = y := by
  refine ⟨T.equivFin ⟨y, hy⟩, (T.equivFin ⟨y, hy⟩).2, ?_⟩
  rw [dif_pos (T.equivFin ⟨y, hy⟩).2]
  simp

theorem fin3_cases {u v : Fin 3} (h : v ≠ u) : v = u + 1 ∨ v = u + 2 := by
  revert u v; decide

theorem fin3_add_one_ne (u : Fin 3) : u + 1 ≠ u + 2 := by revert u; decide

namespace TInput

variable {I : TInput} (hI : I.Valid)
include hI

theorem supp_lt {x : ℕ} (hx : x ∈ supp I.H) : x < I.b := hI.lt_b x hx

theorem R_lt {v : ℕ} (hv : v ∈ I.toTData.R) : v < I.b := by
  simp only [toTData, mem_union, mem_image] at hv
  rcases hv with hv | ⟨x, hx, rfl⟩
  · exact hI.lt_b v hv
  · exact hI.φ_lt_b x hx

theorem card_supp_le : #(supp I.H) ≤ I.b := by
  calc #(supp I.H) ≤ #(range I.b) := card_le_card fun x hx => mem_range.2 (hI.lt_b x hx)
    _ = I.b := card_range _

theorem a_le_s (x : ℕ) : I.a x ≤ I.s := by
  unfold a s
  calc #(I.nb x (I.c x + 1)) ≤ #(supp I.H) := card_le_card (filter_subset _ _)
    _ ≤ I.b := card_supp_le hI
    _ ≤ 2 * I.b := by omega

theorem card_nb₂ {x : ℕ} (hx : x ∈ supp I.H) : #(I.nb x (I.c x + 2)) = I.a x :=
  (hI.divisible x hx).symm

theorem mem_nb {x y : ℕ} {i : Fin 3} : y ∈ I.nb x i ↔ y ∈ supp I.H ∧ s(x, y) ∈ I.H ∧ I.c y = i := by
  simp [nb]

theorem y₁_mem {x j : ℕ} (hj : j < I.a x) : I.y₁ x j ∈ I.nb x (I.c x + 1) := by
  unfold y₁; exact enum_mem hj

theorem y₂_mem {x j : ℕ} (hx : x ∈ supp I.H) (hj : j < I.a x) : I.y₂ x j ∈ I.nb x (I.c x + 2) := by
  unfold y₂; exact enum_mem (by rw [card_nb₂ hI hx]; exact hj)

theorem y₁_inj {x j j' : ℕ} (hj : j < I.a x) (hj' : j' < I.a x) (h : I.y₁ x j = I.y₁ x j') :
    j = j' := by
  unfold y₁ at h; exact enum_inj hj hj' h

theorem y₂_inj {x j j' : ℕ} (hx : x ∈ supp I.H) (hj : j < I.a x) (hj' : j' < I.a x)
    (h : I.y₂ x j = I.y₂ x j') : j = j' := by
  unfold y₂ at h
  exact enum_inj (by rw [card_nb₂ hI hx]; exact hj) (by rw [card_nb₂ hI hx]; exact hj') h

theorem y₁_surj {x y : ℕ} (hy : y ∈ I.nb x (I.c x + 1)) : ∃ j < I.a x, I.y₁ x j = y := by
  obtain ⟨j, hj, h⟩ := enum_surj hy
  exact ⟨j, hj, by unfold y₁; exact h⟩

theorem y₂_surj {x y : ℕ} (hx : x ∈ supp I.H) (hy : y ∈ I.nb x (I.c x + 2)) :
    ∃ j < I.a x, I.y₂ x j = y := by
  obtain ⟨j, hj, h⟩ := enum_surj hy
  exact ⟨j, by rw [← card_nb₂ hI hx]; exact hj, by unfold y₂; exact h⟩

theorem pairCode_lt_of_mem {e : Sym2 ℕ} (he : e ∈ I.H) : pairCode e < I.b ^ 2 := by
  induction e using Sym2.ind with
  | _ x y =>
    exact pairCode_lt (hI.lt_b x (mem_supp.2 ⟨_, he, Sym2.mem_mk_left _ _⟩))
      (hI.lt_b y (mem_supp.2 ⟨_, he, Sym2.mem_mk_right _ _⟩))

theorem zv_ne_sv {e : Sym2 ℕ} (he : e ∈ I.H) (x i : ℕ) : zv I.b e ≠ sv I.b x i :=
  (zv_lt_sv (pairCode_lt_of_mem hI he) x i).ne

theorem zv_inj {e e' : Sym2 ℕ} (h : zv I.b e = zv I.b e') : e = e' := by
  unfold zv at h
  exact pairCode_injective (by omega)

theorem E_ne_O (x j j' : ℕ) : I.E x j ≠ I.O x j' := fun h => by
  have := (sv_injective I.b h).2
  omega

theorem E_inj {x j j' : ℕ} (h : I.E x j = I.E x j') : j = j' := by
  have := (sv_injective I.b h).2; omega

theorem O_inj {x j j' : ℕ} (h : I.O x j = I.O x j') : j = j' := by
  have := (sv_injective I.b h).2; omega

theorem mem_S {x u : ℕ} : u ∈ I.toTData.S x ↔ ∃ i < 2 * I.s, sv I.b x i = u := by
  simp [toTData]

theorem E_mem_S {x j : ℕ} (hj : j < I.s) : I.E x j ∈ I.toTData.S x :=
  mem_S hI |>.2 ⟨2 * j, by omega, rfl⟩

theorem O_mem_S {x j : ℕ} (hj : j < I.s) : I.O x j ∈ I.toTData.S x :=
  mem_S hI |>.2 ⟨2 * j + 1, by omega, rfl⟩

theorem mem_Z_iff {x u : ℕ} : u ∈ I.toTData.Z I.H x ↔ ∃ e ∈ I.H, x ∈ e ∧ zv I.b e = u := by
  simp [TData.Z, toTData, and_assoc]

theorem mem_M₁ {x : ℕ} {f : Sym2 ℕ} : f ∈ I.M₁ x ↔
    (∃ j < I.a x, s(zv I.b s(x, I.y₂ x j), I.O x j) = f) ∨
    (∃ j < I.a x, s(zv I.b s(x, I.y₁ x j), I.E x j) = f) ∨
    (∃ j < I.s, I.a x ≤ j ∧ s(I.E x j, I.O x j) = f) := by
  simp [M₁, or_assoc, and_assoc]

theorem mem_M₂ {x : ℕ} {f : Sym2 ℕ} : f ∈ I.M₂ x ↔ ∃ j < I.s, s(I.E x j, I.O x (swp j)) = f := by
  simp [M₂]

theorem M₂_pm (x : ℕ) : IsPM (I.M₂ x) (I.toTData.S x) := by
  refine ⟨fun f hf => ?_, fun u hu => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := (mem_M₂ hI).1 hf
    refine ⟨by rw [Sym2.mk_isDiag_iff]; exact E_ne_O hI _ _ _, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact E_mem_S hI hj
    · exact O_mem_S hI (I.swp_lt hj)
  · obtain ⟨i, hi, rfl⟩ := (mem_S hI).1 hu
    rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
    · change I.E x j ∈ _ at hu
      refine ⟨s(I.E x j, I.O x (swp j)), ⟨(mem_M₂ hI).2 ⟨j, by unfold s at *; omega, rfl⟩,
        Sym2.mem_mk_left _ _⟩, ?_⟩
      rintro f ⟨hf, huf⟩
      obtain ⟨j', hj', rfl⟩ := (mem_M₂ hI).1 hf
      rcases Sym2.mem_iff.1 huf with h | h
      · rw [E_inj hI h]
      · exact absurd h (E_ne_O hI _ _ _)
    · change I.O x j ∈ _ at hu
      have hj : j < I.s := by unfold s at *; omega
      refine ⟨s(I.E x (swp j), I.O x (swp (swp j))), ⟨(mem_M₂ hI).2 ⟨swp j, I.swp_lt hj, rfl⟩,
        by rw [swp_swp]; exact Sym2.mem_mk_right _ _⟩, ?_⟩
      rintro f ⟨hf, huf⟩
      obtain ⟨j', hj', rfl⟩ := (mem_M₂ hI).1 hf
      rcases Sym2.mem_iff.1 huf with h | h
      · exact absurd h.symm (E_ne_O hI _ _ _)
      · have h' := O_inj hI h
        rw [h', swp_swp]

theorem M_disj {x : ℕ} (hx : x ∈ supp I.H) : Disjoint (I.M₁ x) (I.M₂ x) := by
  refine disjoint_left.2 fun f h₁ h₂ => ?_
  obtain ⟨j, hj, rfl⟩ := (mem_M₂ hI).1 h₂
  rcases (mem_M₁ hI).1 h₁ with ⟨j', hj', h⟩ | ⟨j', hj', h⟩ | ⟨j', hj', ha', h⟩
  · rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact zv_ne_sv hI (((mem_nb hI).1 (y₂_mem hI hx hj')).2.1) _ _ h1
    · exact zv_ne_sv hI (((mem_nb hI).1 (y₂_mem hI hx hj')).2.1) _ _ h1
  · rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact zv_ne_sv hI (((mem_nb hI).1 (y₁_mem hI hj')).2.1) _ _ h1
    · exact zv_ne_sv hI (((mem_nb hI).1 (y₁_mem hI hj')).2.1) _ _ h1
  · rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, -⟩
    · exact swp_ne j ((O_inj hI h2).symm.trans (E_inj hI h1))
    · exact E_ne_O hI _ _ _ h1

theorem M₁_pm {x : ℕ} (hx : x ∈ supp I.H) :
    IsPM (I.M₁ x) (I.toTData.Z I.H x ∪ I.toTData.S x) := by
  have ha := a_le_s hI x
  have hy₁ : ∀ {j}, j < I.a x → s(x, I.y₁ x j) ∈ I.H ∧ I.c (I.y₁ x j) = I.c x + 1 :=
    fun hj => ⟨((mem_nb hI).1 (y₁_mem hI hj)).2.1, ((mem_nb hI).1 (y₁_mem hI hj)).2.2⟩
  have hy₂ : ∀ {j}, j < I.a x → s(x, I.y₂ x j) ∈ I.H ∧ I.c (I.y₂ x j) = I.c x + 2 :=
    fun hj => ⟨((mem_nb hI).1 (y₂_mem hI hx hj)).2.1, ((mem_nb hI).1 (y₂_mem hI hx hj)).2.2⟩
  refine ⟨fun f hf => ?_, fun u hu => ?_⟩
  · rcases (mem_M₁ hI).1 hf with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, -, rfl⟩
    · refine ⟨by rw [Sym2.mk_isDiag_iff]; exact zv_ne_sv hI (hy₂ hj).1 _ _, fun v hv => ?_⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact mem_union_left _ ((mem_Z_iff hI).2 ⟨_, (hy₂ hj).1, Sym2.mem_mk_left _ _, rfl⟩)
      · exact mem_union_right _ (O_mem_S hI (by omega))
    · refine ⟨by rw [Sym2.mk_isDiag_iff]; exact zv_ne_sv hI (hy₁ hj).1 _ _, fun v hv => ?_⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact mem_union_left _ ((mem_Z_iff hI).2 ⟨_, (hy₁ hj).1, Sym2.mem_mk_left _ _, rfl⟩)
      · exact mem_union_right _ (E_mem_S hI (by omega))
    · refine ⟨by rw [Sym2.mk_isDiag_iff]; exact E_ne_O hI _ _ _, fun v hv => ?_⟩
      rcases Sym2.mem_iff.1 hv with rfl | rfl
      · exact mem_union_right _ (E_mem_S hI hj)
      · exact mem_union_right _ (O_mem_S hI hj)
  · rcases mem_union.1 hu with hu | hu
    · obtain ⟨e, he, hxe, rfl⟩ := (mem_Z_iff hI).1 hu
      obtain ⟨y, rfl⟩ : ∃ y, e = s(x, y) := by
        induction e using Sym2.ind with
        | _ p q =>
          rcases Sym2.mem_iff.1 hxe with rfl | rfl
          · exact ⟨q, rfl⟩
          · exact ⟨p, Sym2.eq_swap⟩
      have hysupp : y ∈ supp I.H := mem_supp.2 ⟨_, he, Sym2.mem_mk_right _ _⟩
      rcases fin3_cases (Ne.symm (hI.cross x y he)) with hc | hc
      · obtain ⟨j, hj, rfl⟩ := y₁_surj hI ((mem_nb hI).2 ⟨hysupp, he, hc⟩)
        refine ⟨_, ⟨(mem_M₁ hI).2 (Or.inr (Or.inl ⟨j, hj, rfl⟩)), Sym2.mem_mk_left _ _⟩, ?_⟩
        rintro f ⟨hf, huf⟩
        rcases (mem_M₁ hI).1 hf with ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨j', hj', -, rfl⟩ <;>
          rcases Sym2.mem_iff.1 huf with h | h
        · have := Sym2.congr_right.1 (zv_inj hI h)
          exact absurd ((hy₁ hj).2.symm.trans (by rw [this]; exact (hy₂ hj').2))
            (fin3_add_one_ne _)
        · exact absurd h (zv_ne_sv hI he _ _)
        · rw [y₁_inj hI hj hj' (Sym2.congr_right.1 (zv_inj hI h))]
        · exact absurd h (zv_ne_sv hI he _ _)
        · exact absurd h (zv_ne_sv hI he _ _)
        · exact absurd h (zv_ne_sv hI he _ _)
      · obtain ⟨j, hj, rfl⟩ := y₂_surj hI hx ((mem_nb hI).2 ⟨hysupp, he, hc⟩)
        refine ⟨_, ⟨(mem_M₁ hI).2 (Or.inl ⟨j, hj, rfl⟩), Sym2.mem_mk_left _ _⟩, ?_⟩
        rintro f ⟨hf, huf⟩
        rcases (mem_M₁ hI).1 hf with ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨j', hj', -, rfl⟩ <;>
          rcases Sym2.mem_iff.1 huf with h | h
        · rw [y₂_inj hI hx hj hj' (Sym2.congr_right.1 (zv_inj hI h))]
        · exact absurd h (zv_ne_sv hI he _ _)
        · have := Sym2.congr_right.1 (zv_inj hI h)
          exact absurd ((hy₁ hj').2.symm.trans (by rw [← this]; exact (hy₂ hj).2))
            (fin3_add_one_ne _)
        · exact absurd h (zv_ne_sv hI he _ _)
        · exact absurd h (zv_ne_sv hI he _ _)
        · exact absurd h (zv_ne_sv hI he _ _)
    · obtain ⟨i, hi, rfl⟩ := (mem_S hI).1 hu
      rcases Nat.even_or_odd' i with ⟨j, rfl | rfl⟩
      · have hjs : j < I.s := by omega
        by_cases hja : j < I.a x
        · refine ⟨_, ⟨(mem_M₁ hI).2 (Or.inr (Or.inl ⟨j, hja, rfl⟩)), Sym2.mem_mk_right _ _⟩, ?_⟩
          rintro f ⟨hf, huf⟩
          rcases (mem_M₁ hI).1 hf with ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨j', hj', ha', rfl⟩ <;>
            rcases Sym2.mem_iff.1 huf with h | h
          · exact absurd h.symm (zv_ne_sv hI (hy₂ hj').1 _ _)
          · exact absurd h (E_ne_O hI _ _ _)
          · exact absurd h.symm (zv_ne_sv hI (hy₁ hj').1 _ _)
          · rw [E_inj hI h]
          · exact absurd (E_inj hI h) (by omega)
          · exact absurd h (E_ne_O hI _ _ _)
        · refine ⟨_, ⟨(mem_M₁ hI).2 (Or.inr (Or.inr ⟨j, hjs, not_lt.1 hja, rfl⟩)),
            Sym2.mem_mk_left _ _⟩, ?_⟩
          rintro f ⟨hf, huf⟩
          rcases (mem_M₁ hI).1 hf with ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨j', hj', ha', rfl⟩ <;>
            rcases Sym2.mem_iff.1 huf with h | h
          · exact absurd h.symm (zv_ne_sv hI (hy₂ hj').1 _ _)
          · exact absurd h (E_ne_O hI _ _ _)
          · exact absurd h.symm (zv_ne_sv hI (hy₁ hj').1 _ _)
          · exact absurd (E_inj hI h) (by omega)
          · rw [E_inj hI h]
          · exact absurd h (E_ne_O hI _ _ _)
      · have hjs : j < I.s := by omega
        by_cases hja : j < I.a x
        · refine ⟨_, ⟨(mem_M₁ hI).2 (Or.inl ⟨j, hja, rfl⟩), Sym2.mem_mk_right _ _⟩, ?_⟩
          rintro f ⟨hf, huf⟩
          rcases (mem_M₁ hI).1 hf with ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨j', hj', ha', rfl⟩ <;>
            rcases Sym2.mem_iff.1 huf with h | h
          · exact absurd h.symm (zv_ne_sv hI (hy₂ hj').1 _ _)
          · rw [O_inj hI h]
          · exact absurd h.symm (zv_ne_sv hI (hy₁ hj').1 _ _)
          · exact absurd h.symm (E_ne_O hI _ _ _)
          · exact absurd h.symm (E_ne_O hI _ _ _)
          · exact absurd (O_inj hI h) (by omega)
        · refine ⟨_, ⟨(mem_M₁ hI).2 (Or.inr (Or.inr ⟨j, hjs, not_lt.1 hja, rfl⟩)),
            Sym2.mem_mk_right _ _⟩, ?_⟩
          rintro f ⟨hf, huf⟩
          rcases (mem_M₁ hI).1 hf with ⟨j', hj', rfl⟩ | ⟨j', hj', rfl⟩ | ⟨j', hj', ha', rfl⟩ <;>
            rcases Sym2.mem_iff.1 huf with h | h
          · exact absurd h.symm (zv_ne_sv hI (hy₂ hj').1 _ _)
          · exact absurd (O_inj hI h) (by omega)
          · exact absurd h.symm (zv_ne_sv hI (hy₁ hj').1 _ _)
          · exact absurd h.symm (E_ne_O hI _ _ _)
          · exact absurd h.symm (E_ne_O hI _ _ _)
          · rw [O_inj hI h]

theorem M₁_meets_S {x : ℕ} (hx : x ∈ supp I.H) {f : Sym2 ℕ} (hf : f ∈ I.M₁ x) :
    ∃ v ∈ f, v ∈ I.toTData.S x := by
  have ha := a_le_s hI x
  rcases (mem_M₁ hI).1 hf with ⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨j, hj, -, rfl⟩
  · exact ⟨_, Sym2.mem_mk_right _ _, O_mem_S hI (by omega)⟩
  · exact ⟨_, Sym2.mem_mk_right _ _, E_mem_S hI (by omega)⟩
  · exact ⟨_, Sym2.mem_mk_left _ _, E_mem_S hI hj⟩

/-- **The concrete transformer data are valid.** -/
theorem toTData_valid : I.toTData.Valid I.H where
  loopless := hI.loopless
  map_loopless := hI.map_loopless
  map_inj := hI.map_inj
  supp_R := fun x hx => mem_union_left _ hx
  φ_R := fun x hx => mem_union_right _ (mem_image_of_mem _ hx)
  φ_ne := hI.φ_ne
  z_fresh := fun e _ h => by
    have := R_lt hI h
    change I.b + pairCode e < I.b at this
    omega
  z_inj := fun e _ e' _ h => zv_inj hI h
  S_fresh := fun x _ v hv h => by
    obtain ⟨i, -, rfl⟩ := (mem_S hI).1 hv
    have := R_lt hI h
    unfold sv at this
    omega
  S_disj := fun x _ y _ hxy => disjoint_left.2 fun v hv hv' => by
    obtain ⟨i, -, rfl⟩ := (mem_S hI).1 hv
    obtain ⟨i', -, h⟩ := (mem_S hI).1 hv'
    exact hxy (sv_injective I.b h).1.symm
  z_notMem_S := fun e he x _ h => by
    obtain ⟨i, -, h⟩ := (mem_S hI).1 h
    exact zv_ne_sv hI he x i h.symm
  M₁_pm := fun x hx => M₁_pm hI hx
  M₂_pm := fun x _ => M₂_pm hI x
  M_disj := fun x hx => M_disj hI hx
  M₁_meets_S := fun x hx f hf => M₁_meets_S hI hx hf

end TInput

end BKLOT
