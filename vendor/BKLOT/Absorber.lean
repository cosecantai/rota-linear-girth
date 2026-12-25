/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.AbsorberCount

/-!
# Lemma 6.5 of Barber–Kühn–Lo–Osthus–Taylor, for triangles: absorbers

Let `H = J.G` be tripartite and `K₃`-divisible, with vertices below `β` and `h` edges of each type.
Extend the classes above `β` by residues mod `3`, and place

* the canonical graph `M_h` (hubs `3β + j`, expansion vertices `3 (β + 1 + 3k + t) + j`) below
  `β_H = 3 (β + 1 + 3h)`;
* the `(H, M_h)`-transformer `T_H` of Lemma 6.4 above `β_H`, below `top`;
* `h` vertex-disjoint triangles `K` (vertices `3 (top + k) + j`) below `β_K = 3 (top + h)`;
* the `(K, M_h)`-transformer `T_K` above `β_K`.

Then `A = T_H ∪ T_K ∪ M_h ∪ K` is an *absorber* for `H`: it is edge-disjoint from `H`, and both
`A = (T_H ∪ M_h) ∪ (T_K ∪ K)` and `A ∪ H = (T_H ∪ H) ∪ (T_K ∪ M_h) ∪ K` decompose into triangles.
-/

@[expose] public section

open Finset

namespace BKLOT

/-- All vertices of the edges of `E` lie below `B`. -/
def Below (B : ℕ) (E : Finset (Sym2 ℕ)) : Prop := ∀ f ∈ E, ∀ v ∈ f, v < B

theorem Below.union {B : ℕ} {E E' : Finset (Sym2 ℕ)} (h : Below B E) (h' : Below B E') :
    Below B (E ∪ E') := fun f hf => (mem_union.1 hf).elim (h f) (h' f)

theorem Below.mono {B B' : ℕ} {E : Finset (Sym2 ℕ)} (h : Below B E) (hB : B ≤ B') : Below B' E :=
  fun f hf v hv => (h f hf v hv).trans_le hB

theorem Touches.union' {B : ℕ} {E E' : Finset (Sym2 ℕ)} (h : Touches B E) (h' : Touches B E') :
    Touches B (E ∪ E') := fun f hf => (mem_union.1 hf).elim (h f) (h' f)

theorem Touches.anti {B B' : ℕ} {E : Finset (Sym2 ℕ)} (h : Touches B E) (hB : B' ≤ B) :
    Touches B' E := fun f hf => (h f hf).imp fun _ hv => ⟨hv.1, hB.trans hv.2⟩

theorem disjoint_of_below {B : ℕ} {E E' : Finset (Sym2 ℕ)} (h : Below B E) (h' : Touches B E') :
    Disjoint E E' := disjoint_left.2 fun f hf hf' => by
  obtain ⟨v, hv, hb⟩ := h' f hf'
  exact absurd (h f hf v hv) (not_lt.2 hb)


namespace EInput

section TG

variable {J : EInput} {M : MData} {idx : Sym2 ℕ → ℕ} (hJ : J.Valid) (hM : J.MValid M idx)
include hJ hM

theorem below_TG : Below (J.b₂ + 17 * J.b₂ ^ 2) (J.TG M idx) := by
  intro f hf v hv
  have hb : J.bnd ≤ J.b₂ + 17 * J.b₂ ^ 2 := (bnd_le_b₂ hJ hM).trans (Nat.le_add_right _ _)
  simp only [TG, mem_union] at hf
  rcases hf with ((h | h) | h) | h
  · exact (T₁_lt hJ hM h hv).trans_le (Nat.le_add_right _ _)
  · exact TInput.T_lt (I₂_valid hJ hM) h hv
  · exact (supp_Gin_lt hJ (mem_supp.2 ⟨f, h, hv⟩)).trans_le hb
  · exact (Gatt_lt hJ hM (mem_union_right _ h) hv).trans_le hb

theorem touches_TG : Touches J.β (J.TG M idx) := by
  intro f hf
  simp only [TG, mem_union] at hf
  rcases hf with ((h | h) | h) | h
  · obtain ⟨w, hw, hb⟩ := T₁_fresh hJ hM h
    exact ⟨w, hw, (β_le_bnd hJ hM).trans hb⟩
  · obtain ⟨w, hw, hb⟩ := T₂_fresh hJ hM h
    exact ⟨w, hw, ((β_le_bnd hJ hM).trans (bnd_le_b₂ hJ hM)).trans hb⟩
  · exact ⟨lo f, lo_mem f, (Gin_vertex hJ hM h (lo_mem f)).1⟩
  · obtain ⟨e, -, hfe⟩ := mem_biUnion.1 h
    obtain ⟨j, hj⟩ := mem_attE_a hfe
    exact ⟨_, hj, a_ge e j⟩

theorem below_Mh : Below J.β M.Mh := fun _ hf _ hv => Mh_lt hJ hM hf hv

end TG

variable (J : EInput)

/-- The classes, extended above `β` by residues mod `3`. -/
def cc (v : ℕ) : Fin 3 := if v < J.β then J.c v else ⟨v % 3, Nat.mod_lt _ (by norm_num)⟩

/-- `H` with the extended classes. -/
def JH0 : EInput := ⟨J.G, J.cc, J.β⟩

/-- The common number of edges of each type. -/
def hA : ℕ := J.JH0.hcnt

/-- The canonical graph `M_h` used by the absorber. -/
def MA : MData := ⟨fun j => 3 * J.β + j, fun t k j => 3 * (J.β + 1 + 3 * k + t) + j, J.hA⟩

/-- `H` with the extended classes, with base above `M_h`. -/
def JH : EInput := ⟨J.G, J.cc, 3 * (J.β + 1 + 3 * J.hA)⟩

/-- A bound on the vertices of the `(H, M_h)`-transformer. -/
def top : ℕ := J.JH.b₂ + 17 * J.JH.b₂ ^ 2

/-- The vertices of the triangles. -/
def kv (k : ℕ) (j : Fin 3) : ℕ := 3 * (J.top + k) + j

/-- The `k`-th triangle. -/
def tri (k : ℕ) : Finset ℕ := univ.image (J.kv k)

/-- The `h` disjoint triangles `h K₃`. -/
def KA : Finset (Sym2 ℕ) := (range J.hA).biUnion fun k => triEdges (J.tri k)

/-- `h K₃` with the extended classes. -/
def JK : EInput := ⟨J.KA, J.cc, 3 * (J.top + J.hA)⟩

/-- The enumeration of the edges of `h K₃` by triangle. -/
def idxK (e : Sym2 ℕ) : ℕ := lo e / 3 - J.top

/-- **The absorber of Lemma 6.5.** -/
noncomputable def absorber (idx : Sym2 ℕ → ℕ) : Finset (Sym2 ℕ) :=
  J.JH.TG J.MA idx ∪ J.JK.TG J.MA J.idxK ∪ J.MA.Mh ∪ J.KA

variable {J}

theorem JH_G : J.JH.G = J.G := rfl
theorem JK_G : J.JK.G = J.KA := rfl

theorem JH_β : J.JH.β = 3 * (J.β + 1 + 3 * J.hA) := rfl
theorem JK_β : J.JK.β = 3 * (J.top + J.hA) := rfl

theorem β_le_JHβ : J.β ≤ J.JH.β := by rw [JH_β]; omega

theorem JHβ_le_top : J.JH.β ≤ J.top := by unfold top b₂ bnd; omega

theorem top_le_JKβ : J.top ≤ J.JK.β := by rw [JK_β]; omega

theorem cc_lt {v : ℕ} (hv : v < J.β) : J.cc v = J.c v := by simp [cc, hv]

theorem cc_mul {m : ℕ} (hm : J.β ≤ 3 * m) (j : Fin 3) : J.cc (3 * m + j) = j := by
  have := j.isLt
  simp only [cc, show ¬ 3 * m + (j : ℕ) < J.β by omega, ↓reduceIte]
  apply Fin.ext
  change (3 * m + (j : ℕ)) % 3 = j
  omega

theorem kv_inj {k k' : ℕ} {i i' : Fin 3} (h : J.kv k i = J.kv k' i') : k = k' ∧ i = i' := by
  unfold kv at h
  have := i.isLt
  have := i'.isLt
  exact ⟨by omega, Fin.ext (by omega)⟩

theorem cc_kv (k : ℕ) (i : Fin 3) : J.cc (J.kv k i) = i := by
  have := J.β_le_JHβ
  have := J.JHβ_le_top
  exact cc_mul (by omega) i

theorem mem_tri {k v : ℕ} : v ∈ J.tri k ↔ ∃ i, v = J.kv k i := by
  simp [tri, eq_comm]

theorem card_tri (k : ℕ) : #(J.tri k) = 3 := by
  rw [tri, card_image_of_injective _ (fun i i' h => (J.kv_inj h).2)]
  simp

theorem mem_KA {e : Sym2 ℕ} :
    e ∈ J.KA ↔ ∃ k < J.hA, ∃ i j, i ≠ j ∧ e = s(J.kv k i, J.kv k j) := by
  simp only [KA, mem_biUnion, mem_range, mem_triEdges]
  constructor
  · rintro ⟨k, hk, hv, hd⟩
    induction e using Sym2.ind with
    | _ x y =>
      obtain ⟨i, rfl⟩ := J.mem_tri.1 (hv x (Sym2.mem_mk_left _ _))
      obtain ⟨j, rfl⟩ := J.mem_tri.1 (hv _ (Sym2.mem_mk_right _ _))
      refine ⟨k, hk, i, j, fun h => hd ?_, rfl⟩
      rw [h]
      exact Sym2.mk_isDiag_iff.2 rfl
  · rintro ⟨k, hk, i, j, hij, rfl⟩
    refine ⟨k, hk, fun v hv => ?_, fun h => hij (J.kv_inj (Sym2.mk_isDiag_iff.1 h)).2⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> exact J.mem_tri.2 ⟨_, rfl⟩

theorem supp_KA {x : ℕ} (hx : x ∈ supp J.KA) : ∃ k < J.hA, ∃ i, x = J.kv k i := by
  obtain ⟨f, hf, hxf⟩ := mem_supp.1 hx
  obtain ⟨k, hk, i, j, -, rfl⟩ := J.mem_KA.1 hf
  rcases Sym2.mem_iff.1 hxf with rfl | rfl
  · exact ⟨k, hk, i, rfl⟩
  · exact ⟨k, hk, j, rfl⟩

theorem below_KA : Below J.JK.β J.KA := by
  intro f hf v hv
  obtain ⟨k, hk, i, rfl⟩ := supp_KA (mem_supp.2 ⟨f, hf, hv⟩)
  rw [JK_β]
  unfold kv
  have := i.isLt
  omega

theorem touches_KA : Touches J.top J.KA := by
  intro f hf
  obtain ⟨k, hk, i, h⟩ := supp_KA (mem_supp.2 ⟨f, hf, lo_mem f⟩)
  exact ⟨_, lo_mem f, by rw [h]; unfold kv; omega⟩

theorem hasTriDecomp_KA : HasTriDecomp J.KA := by
  refine HasTriDecomp.biUnion (fun k _ => hasTriDecomp_triangle (J.card_tri k))
    (fun k _ k' _ hkk' => disjoint_left.2 fun f h h' => hkk' ?_)
  obtain ⟨i, hi⟩ := J.mem_tri.1 ((mem_triEdges.1 h).1 _ (lo_mem f))
  obtain ⟨i', hi'⟩ := J.mem_tri.1 ((mem_triEdges.1 h').1 _ (lo_mem f))
  exact (J.kv_inj (hi.symm.trans hi')).1

theorem nb_kv {k : ℕ} (hk : k < J.hA) {i j : Fin 3} (hij : i ≠ j) :
    (supp J.KA).filter (fun y => s(J.kv k i, y) ∈ J.KA ∧ J.cc y = j) = {J.kv k j} := by
  ext y
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨-, hy, hyc⟩
    obtain ⟨k', -, i', j', -, h⟩ := J.mem_KA.1 hy
    rcases Sym2.eq_iff.1 h with ⟨h1, rfl⟩ | ⟨h1, rfl⟩ <;> obtain ⟨rfl, -⟩ := J.kv_inj h1 <;>
      rw [cc_kv] at hyc <;> rw [hyc]
  · rintro rfl
    have hm : s(J.kv k i, J.kv k j) ∈ J.KA := J.mem_KA.2 ⟨k, hk, i, j, hij, rfl⟩
    exact ⟨mem_supp.2 ⟨_, hm, Sym2.mem_mk_right _ _⟩, hm, cc_kv k j⟩

/-- `h K₃` with the extended classes is a valid expansion input. -/
theorem JK_valid : J.JK.Valid where
  loopless := fun e he => by
    obtain ⟨k, -, i, j, hij, rfl⟩ := J.mem_KA.1 he
    exact fun h => hij (J.kv_inj (Sym2.mk_isDiag_iff.1 h)).2
  cross := fun x y h => by
    change J.cc x ≠ J.cc y
    obtain ⟨k, -, i, j, hij, h⟩ := J.mem_KA.1 h
    rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rw [cc_kv, cc_kv]
    · exact hij
    · exact hij.symm
  lt_β := fun x hx => by
    obtain ⟨f, hf, hxf⟩ := mem_supp.1 hx
    exact below_KA f hf x hxf
  divisible := fun x hx => by
    change #((supp J.KA).filter fun y => s(x, y) ∈ J.KA ∧ J.cc y = J.cc x + 1) =
      #((supp J.KA).filter fun y => s(x, y) ∈ J.KA ∧ J.cc y = J.cc x + 2)
    obtain ⟨k, hk, i, rfl⟩ := supp_KA hx
    rw [cc_kv, nb_kv hk (fin3_ne_add_one i), nb_kv hk (fin3_ne_add_two i), card_singleton,
      card_singleton]

theorem idxK_kv (k : ℕ) (i j : Fin 3) : J.idxK s(J.kv k i, J.kv k j) = k := by
  unfold idxK
  rw [lo_mk]
  have := i.isLt
  have := j.isLt
  rcases min_choice (J.kv k i) (J.kv k j) with h | h <;> rw [h] <;> unfold kv <;> omega

theorem typK (k : ℕ) (i j : Fin 3) : J.JK.typ s(J.kv k i, J.kv k j) = third i j := by
  rw [typ_mk]
  exact congrArg₂ third (J.cc_kv k i) (J.cc_kv k j)

variable (hJ : J.Valid)
include hJ

/-- `H` with the extended classes is a valid expansion input. -/
theorem JH_valid : J.JH.Valid where
  loopless := hJ.loopless
  cross := fun x y h => by
    change J.cc x ≠ J.cc y
    rw [cc_lt (G_lt hJ h x (Sym2.mem_mk_left _ _)), cc_lt (G_lt hJ h y (Sym2.mem_mk_right _ _))]
    exact hJ.cross x y h
  lt_β := fun x hx => (hJ.lt_β x hx).trans_le J.β_le_JHβ
  divisible := fun x hx => by
    have e : ∀ y ∈ supp J.G, J.cc y = J.c y := fun y hy => cc_lt (hJ.lt_β y hy)
    have key : ∀ i : Fin 3, (supp J.G).filter (fun y => s(x, y) ∈ J.G ∧ J.cc y = J.cc x + i) =
        (supp J.G).filter (fun y => s(x, y) ∈ J.G ∧ J.c y = J.c x + i) :=
      fun i => filter_congr fun y hy => by rw [e y hy, e x hx]
    change #((supp J.G).filter fun y => s(x, y) ∈ J.G ∧ J.cc y = J.cc x + 1) =
      #((supp J.G).filter fun y => s(x, y) ∈ J.G ∧ J.cc y = J.cc x + 2)
    rw [key, key]
    exact hJ.divisible x hx

/-- There is an enumeration making `M_h` valid for `H`. -/
theorem exists_JH_idx : ∃ idx, J.JH.MValid J.MA idx := by
  obtain ⟨idx, h1, h2, h3⟩ := exists_idx (JH_valid hJ)
  refine ⟨idx, fun j => ?_, fun t k hk j => ?_, fun j => ?_, fun t k hk j => ?_,
    fun t t' k k' j j' hk hk' h => ?_, fun i t k j hk => ?_, h1, h2, h3⟩
  · change 3 * J.β + j < 3 * (J.β + 1 + 3 * J.hA)
    have := j.isLt
    omega
  · change k < J.hA at hk
    change 3 * (J.β + 1 + 3 * k + t) + j < 3 * (J.β + 1 + 3 * J.hA)
    have := j.isLt
    have := t.isLt
    omega
  · exact cc_mul (by omega) j
  · exact cc_mul (m := J.β + 1 + 3 * k + t) (by omega) j
  · change 3 * (J.β + 1 + 3 * k + t) + j = 3 * (J.β + 1 + 3 * k' + t') + j' at h
    have := j.isLt
    have := t.isLt
    have := j'.isLt
    have := t'.isLt
    exact ⟨Fin.ext (by omega), by omega, Fin.ext (by omega)⟩
  · change 3 * J.β + i ≠ 3 * (J.β + 1 + 3 * k + t) + j
    have := i.isLt
    omega

variable {idx : Sym2 ℕ → ℕ} (hM : J.JH.MValid J.MA idx)
include hM

omit hJ in
/-- `M_h` is valid for `h K₃` with the enumeration by triangle. -/
theorem JK_mvalid : J.JK.MValid J.MA J.idxK where
  mv_lt := fun j => by
    have := hM.mv_lt j
    have := J.JHβ_le_top
    rw [JK_β]
    omega
  wv_lt := fun t k hk j => by
    have := hM.wv_lt t k hk j
    have := J.JHβ_le_top
    rw [JK_β]
    omega
  mv_cls := hM.mv_cls
  wv_cls := hM.wv_cls
  wv_inj := hM.wv_inj
  mv_ne_wv := hM.mv_ne_wv
  idx_lt := fun e he => by
    obtain ⟨k, hk, i, j, -, rfl⟩ := J.mem_KA.1 he
    rw [idxK_kv]
    exact hk
  idx_inj := fun e he e' he' ht hi => by
    obtain ⟨k, -, i, j, hij, rfl⟩ := J.mem_KA.1 he
    obtain ⟨k', -, i', j', hij', rfl⟩ := J.mem_KA.1 he'
    rw [idxK_kv, idxK_kv] at hi
    subst hi
    rw [typK, typK] at ht
    rcases third_eq_iff hij hij' ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact Sym2.eq_swap
  idx_surj := fun t k hk => by
    refine ⟨s(J.kv k (t + 1), J.kv k (t + 2)), J.mem_KA.2 ⟨k, hk, _, _, ?_, rfl⟩, ?_,
      idxK_kv k _ _⟩
    · revert t; decide
    · rw [typK]; revert t; decide

theorem touches_Mh : Touches J.β J.MA.Mh := by
  intro f hf
  refine ⟨lo f, lo_mem f, ?_⟩
  simp only [MData.Mh, mem_biUnion, mem_univ, true_and, mem_range] at hf
  obtain ⟨t, k, hk, hf⟩ := hf
  rcases Mblock_vertex (JH_valid hJ) hM hf (lo_mem f) with ⟨i, h⟩ | ⟨j, h⟩ <;> rw [h]
  · change J.β ≤ 3 * J.β + i; omega
  · change J.β ≤ 3 * (J.β + 1 + 3 * k + t) + j; omega

/-- **Lemma 6.5: the absorber is edge-disjoint from `H`.** -/
theorem disjoint_absorber : Disjoint (J.absorber idx) J.G := by
  have hJH := JH_valid hJ
  have hMK := JK_mvalid hM
  unfold absorber
  refine (disjoint_of_below (B := J.β) (fun f hf v hv => G_lt hJ hf v hv) ?_).symm
  exact (((touches_TG hJH hM).anti J.β_le_JHβ).union' ((touches_TG J.JK_valid hMK).anti
    (J.β_le_JHβ.trans (J.JHβ_le_top.trans J.top_le_JKβ)))).union' (touches_Mh hJ hM) |>.union'
    (J.touches_KA.anti (J.β_le_JHβ.trans J.JHβ_le_top))

/-- **Lemma 6.5: the absorber decomposes into triangles.** -/
theorem hasTriDecomp_absorber : HasTriDecomp (J.absorber idx) := by
  have hJH := JH_valid hJ
  have hMK := JK_mvalid hM
  have heq : J.absorber idx =
      (J.JH.TG J.MA idx ∪ J.MA.Mh) ∪ (J.JK.TG J.MA J.idxK ∪ J.KA) := by
    unfold absorber
    ac_rfl
  have d1 := hasTriDecomp_TG_union_Mh hJH hM
  have d2 := hasTriDecomp_TG_union_G J.JK_valid hMK
  rw [JK_G] at d2
  have bTH : Below J.top (J.JH.TG J.MA idx) := by unfold top; exact below_TG hJH hM
  rw [heq]
  refine d1.union d2 ?_
  refine disjoint_of_below (B := J.top) (bTH.union
    ((below_Mh hJH hM).mono J.JHβ_le_top)) ?_
  exact ((touches_TG J.JK_valid hMK).anti J.top_le_JKβ).union' J.touches_KA

/-- **Lemma 6.5: the absorber together with `H` decomposes into triangles.** -/
theorem hasTriDecomp_absorber_union : HasTriDecomp (J.absorber idx ∪ J.G) := by
  have hJH := JH_valid hJ
  have hMK := JK_mvalid hM
  have bH : Below J.top J.G := fun f hf v hv =>
    (G_lt hJ hf v hv).trans_le (J.β_le_JHβ.trans J.JHβ_le_top)
  have tTK : Touches J.top (J.JK.TG J.MA J.idxK) :=
    (touches_TG J.JK_valid hMK).anti J.top_le_JKβ
  have heq : J.absorber idx ∪ J.G =
      ((J.JH.TG J.MA idx ∪ J.G) ∪ (J.JK.TG J.MA J.idxK ∪ J.MA.Mh)) ∪ J.KA := by
    unfold absorber
    ac_rfl
  have d1 := hasTriDecomp_TG_union_G hJH hM
  rw [JH_G] at d1
  have d2 := hasTriDecomp_TG_union_Mh J.JK_valid hMK
  have bTH : Below J.top (J.JH.TG J.MA idx) := by unfold top; exact below_TG hJH hM
  rw [heq]
  refine (d1.union d2 ?_).union J.hasTriDecomp_KA ?_
  · refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨disjoint_of_below bTH tTK,
      (disjoint_of_below (below_Mh hJH hM) (touches_TG hJH hM)).symm⟩,
      disjoint_union_right.2 ⟨disjoint_of_below bH tTK,
        disjoint_of_below (fun f hf v hv => G_lt hJ hf v hv) (touches_Mh hJ hM)⟩⟩
  · refine disjoint_union_left.2 ⟨disjoint_of_below (bTH.union bH) J.touches_KA,
      disjoint_union_left.2 ⟨(disjoint_of_below J.below_KA (touches_TG J.JK_valid hMK)).symm,
        disjoint_of_below ((below_Mh hJH hM).mono J.JHβ_le_top) J.touches_KA⟩⟩

end EInput

/-- **Lemma 6.5 for triangles.** Every tripartite `K₃`-divisible edge set has an absorber: an
edge-disjoint edge set `A` such that both `A` and `A ∪ H` decompose into triangles. -/
theorem exists_absorber {J : EInput} (hJ : J.Valid) :
    ∃ A : Finset (Sym2 ℕ), Disjoint A J.G ∧ HasTriDecomp A ∧ HasTriDecomp (A ∪ J.G) := by
  obtain ⟨idx, hM⟩ := EInput.exists_JH_idx hJ
  exact ⟨_, EInput.disjoint_absorber hJ hM, EInput.hasTriDecomp_absorber hJ hM,
    EInput.hasTriDecomp_absorber_union hJ hM⟩

end BKLOT
