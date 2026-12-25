/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.StarMatching

/-!
# Transformers (Lemma 6.1 of Barber–Kühn–Lo–Osthus–Taylor, Claim 1, for triangles)

Let `φ` map the vertices of an edge set `H` to roots disjoint from them, injectively on the edges
and without creating loops (so `H' = φ(H)` is obtained from `H` by identifying vertices). Give every
edge `e` of `H` a fresh vertex `z e`, every vertex `x` of `H` a fresh set `S x`, a perfect matching
`M₁ x` of `Z x ∪ S x` (where `Z x` is the set of the `z e` with `x ∈ e`) every edge of which meets
`S x`, and a perfect matching `M₂ x` of `S x` edge-disjoint from `M₁ x`. Then

`T = ⋃ₑ {z e – x : x ∈ e} ∪ ⋃ₑ {z e – φ x : x ∈ e} ∪ ⋃ₓ (x – S x ∪ φ x – S x) ∪ ⋃ₓ M₁ x ∪ ⋃ₓ M₂ x`

is an `(H, H')`-transformer: `T ∪ H` and `T ∪ H'` both decompose into triangles. For `T ∪ H` the
triangles are `{z e} ∪ e`, `{φ x} ∪ f` (`f ∈ M₁ x`) and `{x} ∪ f` (`f ∈ M₂ x`); for `T ∪ H'` they
are `{z e} ∪ φ(e)`, `{x} ∪ f` (`f ∈ M₁ x`) and `{φ x} ∪ f` (`f ∈ M₂ x`).
-/

@[expose] public section

open Finset

namespace BKLOT

/-- The data of a transformer for `H`. -/
structure TData where
  /-- The identification map. -/
  φ : ℕ → ℕ
  /-- The fresh vertex of each edge. -/
  z : Sym2 ℕ → ℕ
  /-- The fresh set of each vertex. -/
  S : ℕ → Finset ℕ
  /-- The first matching at each vertex. -/
  M₁ : ℕ → Finset (Sym2 ℕ)
  /-- The second matching at each vertex. -/
  M₂ : ℕ → Finset (Sym2 ℕ)
  /-- The roots: the vertices of `H` and of `φ(H)`. -/
  R : Finset ℕ

namespace TData

variable (H : Finset (Sym2 ℕ)) (D : TData)

/-- The fresh vertices of the edges at `x`. -/
def Z (x : ℕ) : Finset ℕ := (H.filter (x ∈ ·)).image D.z

/-- The image `φ(H)`. -/
def H' : Finset (Sym2 ℕ) := H.image (Sym2.map D.φ)

/-- The conditions on the data. -/
structure Valid : Prop where
  loopless : ∀ e ∈ H, ¬ e.IsDiag
  map_loopless : ∀ e ∈ H, ¬ (e.map D.φ).IsDiag
  map_inj : Set.InjOn (Sym2.map D.φ) H
  supp_R : ∀ x ∈ supp H, x ∈ D.R
  φ_R : ∀ x ∈ supp H, D.φ x ∈ D.R
  φ_ne : ∀ x ∈ supp H, ∀ y ∈ supp H, D.φ x ≠ y
  z_fresh : ∀ e ∈ H, D.z e ∉ D.R
  z_inj : Set.InjOn D.z H
  S_fresh : ∀ x ∈ supp H, ∀ v ∈ D.S x, v ∉ D.R
  S_disj : ∀ x ∈ supp H, ∀ y ∈ supp H, x ≠ y → Disjoint (D.S x) (D.S y)
  z_notMem_S : ∀ e ∈ H, ∀ x ∈ supp H, D.z e ∉ D.S x
  M₁_pm : ∀ x ∈ supp H, IsPM (D.M₁ x) (D.Z H x ∪ D.S x)
  M₂_pm : ∀ x ∈ supp H, IsPM (D.M₂ x) (D.S x)
  M_disj : ∀ x ∈ supp H, Disjoint (D.M₁ x) (D.M₂ x)
  M₁_meets_S : ∀ x ∈ supp H, ∀ f ∈ D.M₁ x, ∃ v ∈ f, v ∈ D.S x

/-- The transformer. -/
def T : Finset (Sym2 ℕ) :=
  ((supp H).biUnion fun x => star x (D.Z H x)) ∪
    ((supp H).biUnion fun x => star (D.φ x) (D.Z H x)) ∪
    ((supp H).biUnion fun x => star x (D.S x) ∪ star (D.φ x) (D.S x)) ∪
    ((supp H).biUnion D.M₁) ∪ ((supp H).biUnion D.M₂)

variable {H D}

theorem mem_Z {x v : ℕ} : v ∈ D.Z H x ↔ ∃ e ∈ H, x ∈ e ∧ D.z e = v := by
  simp [Z, and_assoc]

/-- A non-loop pair all of whose vertices lie in `e` is `e`. -/
theorem eq_of_subset {f e : Sym2 ℕ} (hf : ¬ f.IsDiag) (h : ∀ v ∈ f, v ∈ e) : f = e := by
  induction f using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using hf
    exact ((Sym2.mem_and_mem_iff hab).1 ⟨h a (Sym2.mem_mk_left _ _),
      h b (Sym2.mem_mk_right _ _)⟩).symm

section Valid

variable (hv : D.Valid H)
include hv

theorem Z_fresh {x v : ℕ} (h : v ∈ D.Z H x) : v ∉ D.R := by
  obtain ⟨e, he, -, rfl⟩ := mem_Z.1 h
  exact hv.z_fresh e he

theorem P_fresh {x v : ℕ} (hx : x ∈ supp H) (h : v ∈ D.Z H x ∪ D.S x) : v ∉ D.R := by
  rcases mem_union.1 h with h | h
  · exact Z_fresh hv h
  · exact hv.S_fresh x hx v h

theorem M₁_fresh {x : ℕ} (hx : x ∈ supp H) {f : Sym2 ℕ} (hf : f ∈ D.M₁ x) {v : ℕ}
    (hvf : v ∈ f) : v ∉ D.R :=
  P_fresh hv hx ((hv.M₁_pm x hx).1 f hf |>.2 v hvf)

theorem M₂_fresh {x : ℕ} (hx : x ∈ supp H) {f : Sym2 ℕ} (hf : f ∈ D.M₂ x) {v : ℕ}
    (hvf : v ∈ f) : v ∉ D.R :=
  hv.S_fresh x hx v ((hv.M₂_pm x hx).1 f hf |>.2 v hvf)

end Valid

/-- A star from a root is disjoint from an edge set without roots. -/
theorem disjoint_star_fresh {R : Finset ℕ} {c : ℕ} (hc : c ∈ R) (P : Finset ℕ)
    {M : Finset (Sym2 ℕ)} (hM : ∀ f ∈ M, ∀ v ∈ f, v ∉ R) : Disjoint (star c P) M := by
  refine disjoint_left.2 fun f hf hfM => ?_
  obtain ⟨u, -, rfl⟩ := mem_star.1 hf
  exact hM _ hfM c (Sym2.mem_mk_left _ _) hc

/-- Two stars from roots to fresh sets are disjoint unless they share the centre and a leaf. -/
theorem disjoint_star_star {R : Finset ℕ} {c c' : ℕ} (hc : c ∈ R) (hc' : c' ∈ R)
    {P P' : Finset ℕ} (hP : ∀ v ∈ P, v ∉ R) (hP' : ∀ v ∈ P', v ∉ R)
    (h : c = c' → Disjoint P P') : Disjoint (star c P) (star c' P') := by
  refine disjoint_left.2 fun f hf hf' => ?_
  obtain ⟨u, hu, rfl⟩ := mem_star.1 hf
  obtain ⟨u', hu', heq⟩ := mem_star.1 hf'
  rcases Sym2.eq_iff.1 heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact disjoint_left.1 (h rfl) hu hu'
  · exact hP' _ hu' hc

/-- A star from `c` and a family of stars and matchings at other centres. -/
theorem star_union_pm_decomp {c : ℕ} {P : Finset ℕ} {M : Finset (Sym2 ℕ)} (hcP : c ∉ P)
    (hM : IsPM M P) : HasTriDecomp (star c P ∪ M) := hasTriDecomp_star_union hcP hM

/-! ### The three families of triangles for `T ∪ H` -/

variable (H D)

/-- The triangles `{z e} ∪ e`. -/
def famA : Finset (Sym2 ℕ) := H.biUnion fun e => triEdges (apex (D.z e) e)

/-- The triangles `{φ x} ∪ f`, `f ∈ M₁ x`. -/
def famB : Finset (Sym2 ℕ) :=
  (supp H).biUnion fun x => star (D.φ x) (D.Z H x ∪ D.S x) ∪ D.M₁ x

/-- The triangles `{x} ∪ f`, `f ∈ M₂ x`. -/
def famC : Finset (Sym2 ℕ) := (supp H).biUnion fun x => star x (D.S x) ∪ D.M₂ x

variable {H D}

section Valid

variable (hv : D.Valid H)
include hv

theorem mem_supp_of_mem {e : Sym2 ℕ} (he : e ∈ H) {x : ℕ} (hx : x ∈ e) : x ∈ supp H :=
  mem_supp.2 ⟨e, he, hx⟩

theorem z_notMem_edge {e : Sym2 ℕ} (he : e ∈ H) : D.z e ∉ e := fun h =>
  hv.z_fresh e he (hv.supp_R _ (mem_supp_of_mem hv he h))

/-- An edge of the triangle `{z e} ∪ e` with both ends fresh does not exist. -/
theorem not_fresh_pair_apex {e : Sym2 ℕ} (he : e ∈ H) {f : Sym2 ℕ}
    (hf : f ∈ triEdges (apex (D.z e) e)) (hfr : ∀ v ∈ f, v ∉ D.R) : False := by
  rw [mem_triEdges] at hf
  induction f using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using hf.2
    have ha := hf.1 a (Sym2.mem_mk_left _ _)
    have hb := hf.1 b (Sym2.mem_mk_right _ _)
    simp only [apex, mem_insert, Sym2.mem_toFinset] at ha hb
    have ha' : a = D.z e := ha.resolve_right fun h =>
      hfr a (Sym2.mem_mk_left _ _) (hv.supp_R _ (mem_supp_of_mem hv he h))
    have hb' : b = D.z e := hb.resolve_right fun h =>
      hfr b (Sym2.mem_mk_right _ _) (hv.supp_R _ (mem_supp_of_mem hv he h))
    exact hab (ha'.trans hb'.symm)

theorem famA_decomp : HasTriDecomp (famA H D) := by
  classical
  refine HasTriDecomp.biUnion (fun e he => hasTriDecomp_triangle
    (card_apex (hv.loopless e he) (z_notMem_edge hv he))) ?_
  intro e he e' he' hne
  refine disjoint_left.2 fun f hf hf' => hne ?_
  have key : ∀ {e e' : Sym2 ℕ}, e ∈ H → e' ∈ H → f ∈ triEdges (apex (D.z e) e) →
      f ∈ triEdges (apex (D.z e') e') → D.z e ∈ f → e = e' := by
    intro e e' he he' hf hf' hz
    have := (mem_triEdges.1 hf').1 _ hz
    simp only [apex, mem_insert, Sym2.mem_toFinset] at this
    rcases this with h | h
    · exact hv.z_inj he he' h
    · exact absurd (hv.supp_R _ (mem_supp_of_mem hv he' h)) (hv.z_fresh e he)
  by_cases hz : D.z e ∈ f
  · exact key he he' hf hf' hz
  by_cases hz' : D.z e' ∈ f
  · exact (key he' he hf' hf hz').symm
  have h1 : f = e := eq_of_subset (mem_triEdges.1 hf).2 fun v hv' => by
    have := (mem_triEdges.1 hf).1 v hv'
    simp only [apex, mem_insert, Sym2.mem_toFinset] at this
    exact this.resolve_left fun h => hz (h ▸ hv')
  have h2 : f = e' := eq_of_subset (mem_triEdges.1 hf').2 fun v hv' => by
    have := (mem_triEdges.1 hf').1 v hv'
    simp only [apex, mem_insert, Sym2.mem_toFinset] at this
    exact this.resolve_left fun h => hz' (h ▸ hv')
  exact h1.symm.trans h2

theorem Z_disjoint {x y : ℕ} (hx : x ∈ supp H) (hy : y ∈ supp H) (hxy : x ≠ y)
    (hφ : D.φ x = D.φ y) : Disjoint (D.Z H x ∪ D.S x) (D.Z H y ∪ D.S y) := by
  refine disjoint_left.2 fun v hvx hvy => ?_
  rcases mem_union.1 hvx with h1 | h1 <;> rcases mem_union.1 hvy with h2 | h2
  · obtain ⟨e, he, hxe, rfl⟩ := mem_Z.1 h1
    obtain ⟨e', he', hye', heq⟩ := mem_Z.1 h2
    have hee : e' = e := hv.z_inj he' he heq
    subst hee
    have : e' = s(x, y) := (Sym2.mem_and_mem_iff hxy).1 ⟨hxe, hye'⟩
    apply hv.map_loopless e' he'
    rw [this, Sym2.map_mk, hφ]
    exact Sym2.mk_isDiag_iff.2 rfl
  · obtain ⟨e, he, -, rfl⟩ := mem_Z.1 h1
    exact hv.z_notMem_S e he y hy h2
  · obtain ⟨e, he, -, rfl⟩ := mem_Z.1 h2
    exact hv.z_notMem_S e he x hx h1
  · exact disjoint_left.1 (hv.S_disj x hx y hy hxy) h1 h2

theorem M₁_disjoint {x y : ℕ} (hx : x ∈ supp H) (hy : y ∈ supp H) (hxy : x ≠ y) :
    Disjoint (D.M₁ x) (D.M₁ y) := by
  refine disjoint_left.2 fun f hf hf' => ?_
  obtain ⟨v, hvf, hvS⟩ := hv.M₁_meets_S x hx f hf
  have := (hv.M₁_pm y hy).1 f hf' |>.2 v hvf
  rcases mem_union.1 this with h | h
  · obtain ⟨e, he, -, rfl⟩ := mem_Z.1 h
    exact hv.z_notMem_S e he x hx hvS
  · exact disjoint_left.1 (hv.S_disj x hx y hy hxy) hvS h

theorem M₁_M₂_disjoint {x y : ℕ} (hx : x ∈ supp H) (hy : y ∈ supp H) :
    Disjoint (D.M₁ x) (D.M₂ y) := by
  by_cases hxy : x = y
  · subst hxy; exact hv.M_disj x hx
  refine disjoint_left.2 fun f hf hf' => ?_
  obtain ⟨v, hvf, hvS⟩ := hv.M₁_meets_S x hx f hf
  exact disjoint_left.1 (hv.S_disj x hx y hy hxy) hvS ((hv.M₂_pm y hy).1 f hf' |>.2 v hvf)

theorem M₂_disjoint {x y : ℕ} (hx : x ∈ supp H) (hy : y ∈ supp H) (hxy : x ≠ y) :
    Disjoint (D.M₂ x) (D.M₂ y) := by
  refine disjoint_left.2 fun f hf hf' => ?_
  have hd := (hv.M₂_pm x hx).1 f hf
  induction f using Sym2.ind with
  | _ a b =>
    exact disjoint_left.1 (hv.S_disj x hx y hy hxy) (hd.2 a (Sym2.mem_mk_left _ _))
      ((hv.M₂_pm y hy).1 _ hf' |>.2 a (Sym2.mem_mk_left _ _))

theorem P_notMem {x c : ℕ} (hx : x ∈ supp H) (hc : c ∈ D.R) : c ∉ D.Z H x ∪ D.S x :=
  fun h => P_fresh hv hx h hc

theorem famB_decomp : HasTriDecomp (famB H D) := by
  classical
  refine HasTriDecomp.biUnion (fun x hx => hasTriDecomp_star_union
    (P_notMem hv hx (hv.φ_R x hx)) (hv.M₁_pm x hx)) ?_
  intro x hx y hy hxy
  have hx' : x ∈ supp H := hx
  have hy' : y ∈ supp H := hy
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
    disjoint_union_right.2 ⟨?_, M₁_disjoint hv hx' hy' hxy⟩⟩
  · exact disjoint_star_star (hv.φ_R x hx') (hv.φ_R y hy') (fun v h => P_fresh hv hx' h)
      (fun v h => P_fresh hv hy' h) (Z_disjoint hv hx' hy' hxy)
  · exact disjoint_star_fresh (hv.φ_R x hx') _ fun f hf v hvf => M₁_fresh hv hy' hf hvf
  · exact (disjoint_star_fresh (hv.φ_R y hy') _ fun f hf v hvf => M₁_fresh hv hx' hf hvf).symm

theorem famC_decomp : HasTriDecomp (famC H D) := by
  classical
  refine HasTriDecomp.biUnion (fun x hx => hasTriDecomp_star_union
    (fun h => hv.S_fresh x hx x h (hv.supp_R x hx)) (hv.M₂_pm x hx)) ?_
  intro x hx y hy hxy
  have hx' : x ∈ supp H := hx
  have hy' : y ∈ supp H := hy
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
    disjoint_union_right.2 ⟨?_, M₂_disjoint hv hx' hy' hxy⟩⟩
  · exact disjoint_star_star (hv.supp_R x hx') (hv.supp_R y hy') (hv.S_fresh x hx')
      (hv.S_fresh y hy') (fun h => absurd h hxy)
  · exact disjoint_star_fresh (hv.supp_R x hx') _ fun f hf v hvf => M₂_fresh hv hy' hf hvf
  · exact (disjoint_star_fresh (hv.supp_R y hy') _ fun f hf v hvf => M₂_fresh hv hx' hf hvf).symm

/-- An edge of a star from a root `c` with a fresh leaf, lying in `{z e} ∪ e`, has its root in
`e`. -/
theorem star_apex_root {e : Sym2 ℕ} (he : e ∈ H) {c u : ℕ} (hc : c ∈ D.R) (hu : u ∉ D.R)
    (hf : s(c, u) ∈ triEdges (apex (D.z e) e)) : c ∈ e ∧ u = D.z e := by
  have h1 := (mem_triEdges.1 hf).1 c (Sym2.mem_mk_left _ _)
  have h2 := (mem_triEdges.1 hf).1 u (Sym2.mem_mk_right _ _)
  simp only [apex, mem_insert, Sym2.mem_toFinset] at h1 h2
  refine ⟨h1.resolve_left fun h => hv.z_fresh e he (h ▸ hc), h2.resolve_right fun h => hu ?_⟩
  exact hv.supp_R _ (mem_supp_of_mem hv he h)

theorem famA_famB : Disjoint (famA H D) (famB H D) := by
  refine disjoint_left.2 fun f hfA hfB => ?_
  obtain ⟨e, he, hf⟩ := mem_biUnion.1 hfA
  obtain ⟨x, hx, hfx⟩ := mem_biUnion.1 hfB
  rcases mem_union.1 hfx with h | h
  · obtain ⟨u, hu, rfl⟩ := mem_star.1 h
    obtain ⟨hφe, -⟩ := star_apex_root hv he (hv.φ_R x hx) (P_fresh hv hx hu) hf
    exact hv.φ_ne x hx _ (mem_supp_of_mem hv he hφe) rfl
  · exact not_fresh_pair_apex hv he hf fun v hvf => M₁_fresh hv hx h hvf

theorem famA_famC : Disjoint (famA H D) (famC H D) := by
  refine disjoint_left.2 fun f hfA hfC => ?_
  obtain ⟨e, he, hf⟩ := mem_biUnion.1 hfA
  obtain ⟨x, hx, hfx⟩ := mem_biUnion.1 hfC
  rcases mem_union.1 hfx with h | h
  · obtain ⟨u, hu, rfl⟩ := mem_star.1 h
    obtain ⟨-, rfl⟩ := star_apex_root hv he (hv.supp_R x hx) (hv.S_fresh x hx u hu) hf
    exact hv.z_notMem_S e he x hx hu
  · exact not_fresh_pair_apex hv he hf fun v hvf => M₂_fresh hv hx h hvf

theorem famB_famC : Disjoint (famB H D) (famC H D) := by
  refine disjoint_left.2 fun f hfB hfC => ?_
  obtain ⟨x, hx, hfx⟩ := mem_biUnion.1 hfB
  obtain ⟨y, hy, hfy⟩ := mem_biUnion.1 hfC
  rcases mem_union.1 hfx with h | h <;> rcases mem_union.1 hfy with h' | h'
  · exact disjoint_left.1 (disjoint_star_star (hv.φ_R x hx) (hv.supp_R y hy)
      (fun v h => P_fresh hv hx h) (hv.S_fresh y hy) fun h => (hv.φ_ne x hx y hy h).elim) h h'
  · exact disjoint_left.1 (disjoint_star_fresh (hv.φ_R x hx) _
      fun f hf v hvf => M₂_fresh hv hy hf hvf) h h'
  · exact disjoint_left.1 (disjoint_star_fresh (hv.supp_R y hy) _
      fun f hf v hvf => M₁_fresh hv hx hf hvf) h' h
  · exact disjoint_left.1 (M₁_M₂_disjoint hv hx hy) h h'

/-- The triangles `{z e} ∪ e` cover `H` and the edges from the `z e` to the ends of `e`. -/
theorem famA_eq : famA H D = H ∪ (supp H).biUnion fun x => star x (D.Z H x) := by
  ext f
  simp only [famA, mem_union, mem_biUnion]
  constructor
  · rintro ⟨e, he, hf⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using hv.loopless _ he
      have hza : D.z s(a, b) ≠ a := fun h => z_notMem_edge hv he (by rw [h]; exact Sym2.mem_mk_left _ _)
      have hzb : D.z s(a, b) ≠ b := fun h => z_notMem_edge hv he (by rw [h]; exact Sym2.mem_mk_right _ _)
      rw [triEdges_apex hza hzb hab, mem_insert, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact Or.inr ⟨a, mem_supp_of_mem hv he (Sym2.mem_mk_left _ _),
          mem_star.2 ⟨_, mem_Z.2 ⟨_, he, Sym2.mem_mk_left _ _, rfl⟩, Sym2.eq_swap⟩⟩
      · exact Or.inr ⟨b, mem_supp_of_mem hv he (Sym2.mem_mk_right _ _),
          mem_star.2 ⟨_, mem_Z.2 ⟨_, he, Sym2.mem_mk_right _ _, rfl⟩, Sym2.eq_swap⟩⟩
      · exact Or.inl he
  · rintro (hf | ⟨x, hx, hf⟩)
    · exact ⟨f, hf, mem_triEdges.2 ⟨fun v hv' => mem_insert_of_mem (Sym2.mem_toFinset.2 hv'),
        hv.loopless f hf⟩⟩
    · obtain ⟨u, hu, rfl⟩ := mem_star.1 hf
      obtain ⟨e, he, hxe, rfl⟩ := mem_Z.1 hu
      refine ⟨e, he, mem_triEdges.2 ⟨fun v hv' => ?_, ?_⟩⟩
      · rcases Sym2.mem_iff.1 hv' with rfl | rfl
        · exact mem_insert_of_mem (Sym2.mem_toFinset.2 hxe)
        · exact mem_insert_self _ _
      · rw [Sym2.mk_isDiag_iff]
        exact fun h => z_notMem_edge hv he (h ▸ hxe)

/-- **`T ∪ H` decomposes into triangles.** -/
theorem hasTriDecomp_T_union : HasTriDecomp (D.T H ∪ H) := by
  classical
  have heq : D.T H ∪ H = famA H D ∪ famB H D ∪ famC H D := by
    rw [famA_eq hv]
    ext f
    simp only [T, famB, famC, mem_union, mem_biUnion, star, mem_image]
    constructor
    · intro h
      rcases h with ((((h | h) | h) | h) | h) | h
      · exact Or.inl (Or.inl (Or.inr h))
      · obtain ⟨x, hx, u, hu, rfl⟩ := h
        exact Or.inl (Or.inr ⟨x, hx, Or.inl ⟨u, Or.inl hu, rfl⟩⟩)
      · obtain ⟨x, hx, (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)⟩ := h
        · exact Or.inr ⟨x, hx, Or.inl ⟨u, hu, rfl⟩⟩
        · exact Or.inl (Or.inr ⟨x, hx, Or.inl ⟨u, Or.inr hu, rfl⟩⟩)
      · obtain ⟨x, hx, h⟩ := h
        exact Or.inl (Or.inr ⟨x, hx, Or.inr h⟩)
      · obtain ⟨x, hx, h⟩ := h
        exact Or.inr ⟨x, hx, Or.inr h⟩
      · exact Or.inl (Or.inl (Or.inl h))
    · intro h
      rcases h with ((h | h) | h) | h
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h))))
      · obtain ⟨x, hx, (⟨u, (hu | hu), rfl⟩ | h)⟩ := h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, u, hu, rfl⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, Or.inr ⟨u, hu, rfl⟩⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨x, hx, h⟩))
      · obtain ⟨x, hx, (⟨u, hu, rfl⟩ | h)⟩ := h
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, Or.inl ⟨u, hu, rfl⟩⟩)))
        · exact Or.inl (Or.inr ⟨x, hx, h⟩)
  rw [heq]
  exact ((famA_decomp hv).union (famB_decomp hv) (famA_famB hv)).union (famC_decomp hv)
    (disjoint_union_left.2 ⟨famA_famC hv, famB_famC hv⟩)

end Valid

/-! ### The three families of triangles for `T ∪ H'` -/

variable (H D)

/-- The triangles `{z e} ∪ φ(e)`. -/
def famA' : Finset (Sym2 ℕ) := H.biUnion fun e => triEdges (apex (D.z e) (e.map D.φ))

/-- The triangles `{x} ∪ f`, `f ∈ M₁ x`. -/
def famB' : Finset (Sym2 ℕ) := (supp H).biUnion fun x => star x (D.Z H x ∪ D.S x) ∪ D.M₁ x

/-- The triangles `{φ x} ∪ f`, `f ∈ M₂ x`. -/
def famC' : Finset (Sym2 ℕ) := (supp H).biUnion fun x => star (D.φ x) (D.S x) ∪ D.M₂ x

variable {H D}

section Valid

variable (hv : D.Valid H)
include hv

theorem map_R {e : Sym2 ℕ} (he : e ∈ H) {v : ℕ} (hve : v ∈ e.map D.φ) : v ∈ D.R ∧
    ∃ x ∈ supp H, D.φ x = v := by
  obtain ⟨x, hx, rfl⟩ := Sym2.mem_map.1 hve
  exact ⟨hv.φ_R x (mem_supp_of_mem hv he hx), x, mem_supp_of_mem hv he hx, rfl⟩

theorem z_notMem_map {e : Sym2 ℕ} (he : e ∈ H) : D.z e ∉ e.map D.φ := fun h =>
  hv.z_fresh e he (map_R hv he h).1

theorem not_fresh_pair_apex' {e : Sym2 ℕ} (he : e ∈ H) {f : Sym2 ℕ}
    (hf : f ∈ triEdges (apex (D.z e) (e.map D.φ))) (hfr : ∀ v ∈ f, v ∉ D.R) : False := by
  rw [mem_triEdges] at hf
  induction f using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := by simpa using hf.2
    have ha := hf.1 a (Sym2.mem_mk_left _ _)
    have hb := hf.1 b (Sym2.mem_mk_right _ _)
    simp only [apex, mem_insert, Sym2.mem_toFinset] at ha hb
    have ha' : a = D.z e := ha.resolve_right fun h =>
      hfr a (Sym2.mem_mk_left _ _) (map_R hv he h).1
    have hb' : b = D.z e := hb.resolve_right fun h =>
      hfr b (Sym2.mem_mk_right _ _) (map_R hv he h).1
    exact hab (ha'.trans hb'.symm)

theorem famA'_decomp : HasTriDecomp (famA' H D) := by
  classical
  refine HasTriDecomp.biUnion (fun e he => hasTriDecomp_triangle
    (card_apex (hv.map_loopless e he) (z_notMem_map hv he))) ?_
  intro e he e' he' hne
  refine disjoint_left.2 fun f hf hf' => hne ?_
  have key : ∀ {e e' : Sym2 ℕ}, e ∈ H → e' ∈ H → f ∈ triEdges (apex (D.z e) (e.map D.φ)) →
      f ∈ triEdges (apex (D.z e') (e'.map D.φ)) → D.z e ∈ f → e = e' := by
    intro e e' he he' hf hf' hz
    have := (mem_triEdges.1 hf').1 _ hz
    simp only [apex, mem_insert, Sym2.mem_toFinset] at this
    rcases this with h | h
    · exact hv.z_inj he he' h
    · exact absurd (map_R hv he' h).1 (hv.z_fresh e he)
  by_cases hz : D.z e ∈ f
  · exact key he he' hf hf' hz
  by_cases hz' : D.z e' ∈ f
  · exact (key he' he hf' hf hz').symm
  have h1 : f = e.map D.φ := eq_of_subset (mem_triEdges.1 hf).2 fun v hv' => by
    have := (mem_triEdges.1 hf).1 v hv'
    simp only [apex, mem_insert, Sym2.mem_toFinset] at this
    exact this.resolve_left fun h => hz (h ▸ hv')
  have h2 : f = e'.map D.φ := eq_of_subset (mem_triEdges.1 hf').2 fun v hv' => by
    have := (mem_triEdges.1 hf').1 v hv'
    simp only [apex, mem_insert, Sym2.mem_toFinset] at this
    exact this.resolve_left fun h => hz' (h ▸ hv')
  exact hv.map_inj he he' (h1.symm.trans h2)

theorem famB'_decomp : HasTriDecomp (famB' H D) := by
  classical
  refine HasTriDecomp.biUnion (fun x hx => hasTriDecomp_star_union
    (P_notMem hv hx (hv.supp_R x hx)) (hv.M₁_pm x hx)) ?_
  intro x hx y hy hxy
  have hx' : x ∈ supp H := hx
  have hy' : y ∈ supp H := hy
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
    disjoint_union_right.2 ⟨?_, M₁_disjoint hv hx' hy' hxy⟩⟩
  · exact disjoint_star_star (hv.supp_R x hx') (hv.supp_R y hy') (fun v h => P_fresh hv hx' h)
      (fun v h => P_fresh hv hy' h) (fun h => absurd h hxy)
  · exact disjoint_star_fresh (hv.supp_R x hx') _ fun f hf v hvf => M₁_fresh hv hy' hf hvf
  · exact (disjoint_star_fresh (hv.supp_R y hy') _ fun f hf v hvf => M₁_fresh hv hx' hf hvf).symm

theorem famC'_decomp : HasTriDecomp (famC' H D) := by
  classical
  refine HasTriDecomp.biUnion (fun x hx => hasTriDecomp_star_union
    (fun h => hv.S_fresh x hx _ h (hv.φ_R x hx)) (hv.M₂_pm x hx)) ?_
  intro x hx y hy hxy
  have hx' : x ∈ supp H := hx
  have hy' : y ∈ supp H := hy
  refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩,
    disjoint_union_right.2 ⟨?_, M₂_disjoint hv hx' hy' hxy⟩⟩
  · exact disjoint_star_star (hv.φ_R x hx') (hv.φ_R y hy') (hv.S_fresh x hx')
      (hv.S_fresh y hy') (fun _ => hv.S_disj x hx' y hy' hxy)
  · exact disjoint_star_fresh (hv.φ_R x hx') _ fun f hf v hvf => M₂_fresh hv hy' hf hvf
  · exact (disjoint_star_fresh (hv.φ_R y hy') _ fun f hf v hvf => M₂_fresh hv hx' hf hvf).symm

theorem star_apex'_root {e : Sym2 ℕ} (he : e ∈ H) {c u : ℕ} (hc : c ∈ D.R) (hu : u ∉ D.R)
    (hf : s(c, u) ∈ triEdges (apex (D.z e) (e.map D.φ))) : c ∈ e.map D.φ ∧ u = D.z e := by
  have h1 := (mem_triEdges.1 hf).1 c (Sym2.mem_mk_left _ _)
  have h2 := (mem_triEdges.1 hf).1 u (Sym2.mem_mk_right _ _)
  simp only [apex, mem_insert, Sym2.mem_toFinset] at h1 h2
  exact ⟨h1.resolve_left fun h => hv.z_fresh e he (h ▸ hc),
    h2.resolve_right fun h => hu (map_R hv he h).1⟩

theorem famA'_famB' : Disjoint (famA' H D) (famB' H D) := by
  refine disjoint_left.2 fun f hfA hfB => ?_
  obtain ⟨e, he, hf⟩ := mem_biUnion.1 hfA
  obtain ⟨x, hx, hfx⟩ := mem_biUnion.1 hfB
  rcases mem_union.1 hfx with h | h
  · obtain ⟨u, hu, rfl⟩ := mem_star.1 h
    obtain ⟨hxe, -⟩ := star_apex'_root hv he (hv.supp_R x hx) (P_fresh hv hx hu) hf
    obtain ⟨-, y, hy, hyx⟩ := map_R hv he hxe
    exact hv.φ_ne y hy x hx hyx
  · exact not_fresh_pair_apex' hv he hf fun v hvf => M₁_fresh hv hx h hvf

theorem famA'_famC' : Disjoint (famA' H D) (famC' H D) := by
  refine disjoint_left.2 fun f hfA hfC => ?_
  obtain ⟨e, he, hf⟩ := mem_biUnion.1 hfA
  obtain ⟨x, hx, hfx⟩ := mem_biUnion.1 hfC
  rcases mem_union.1 hfx with h | h
  · obtain ⟨u, hu, rfl⟩ := mem_star.1 h
    obtain ⟨-, rfl⟩ := star_apex'_root hv he (hv.φ_R x hx) (hv.S_fresh x hx u hu) hf
    exact hv.z_notMem_S e he x hx hu
  · exact not_fresh_pair_apex' hv he hf fun v hvf => M₂_fresh hv hx h hvf

theorem famB'_famC' : Disjoint (famB' H D) (famC' H D) := by
  refine disjoint_left.2 fun f hfB hfC => ?_
  obtain ⟨x, hx, hfx⟩ := mem_biUnion.1 hfB
  obtain ⟨y, hy, hfy⟩ := mem_biUnion.1 hfC
  rcases mem_union.1 hfx with h | h <;> rcases mem_union.1 hfy with h' | h'
  · exact disjoint_left.1 (disjoint_star_star (hv.supp_R x hx) (hv.φ_R y hy)
      (fun v h => P_fresh hv hx h) (hv.S_fresh y hy)
      fun h => (hv.φ_ne y hy x hx h.symm).elim) h h'
  · exact disjoint_left.1 (disjoint_star_fresh (hv.supp_R x hx) _
      fun f hf v hvf => M₂_fresh hv hy hf hvf) h h'
  · exact disjoint_left.1 (disjoint_star_fresh (hv.φ_R y hy) _
      fun f hf v hvf => M₁_fresh hv hx hf hvf) h' h
  · exact disjoint_left.1 (M₁_M₂_disjoint hv hx hy) h h'

/-- The triangles `{z e} ∪ φ(e)` cover `φ(H)` and the edges from the `z e` to the images of the
ends of `e`. -/
theorem famA'_eq : famA' H D = D.H' H ∪ (supp H).biUnion fun x => star (D.φ x) (D.Z H x) := by
  ext f
  simp only [famA', H', mem_union, mem_biUnion, mem_image]
  constructor
  · rintro ⟨e, he, hf⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hab : D.φ a ≠ D.φ b := by simpa using hv.map_loopless _ he
      have hza : D.z s(a, b) ≠ D.φ a := fun h => z_notMem_map hv he (by
        rw [h]; exact Sym2.mem_map.2 ⟨a, Sym2.mem_mk_left _ _, rfl⟩)
      have hzb : D.z s(a, b) ≠ D.φ b := fun h => z_notMem_map hv he (by
        rw [h]; exact Sym2.mem_map.2 ⟨b, Sym2.mem_mk_right _ _, rfl⟩)
      rw [Sym2.map_mk, triEdges_apex hza hzb hab, mem_insert, mem_insert, mem_singleton] at hf
      rcases hf with rfl | rfl | rfl
      · exact Or.inr ⟨a, mem_supp_of_mem hv he (Sym2.mem_mk_left _ _),
          mem_star.2 ⟨_, mem_Z.2 ⟨_, he, Sym2.mem_mk_left _ _, rfl⟩, Sym2.eq_swap⟩⟩
      · exact Or.inr ⟨b, mem_supp_of_mem hv he (Sym2.mem_mk_right _ _),
          mem_star.2 ⟨_, mem_Z.2 ⟨_, he, Sym2.mem_mk_right _ _, rfl⟩, Sym2.eq_swap⟩⟩
      · exact Or.inl ⟨_, he, Sym2.map_mk _ _ _⟩
  · rintro (⟨e, he, rfl⟩ | ⟨x, hx, hf⟩)
    · exact ⟨e, he, mem_triEdges.2 ⟨fun v hv' => mem_insert_of_mem (Sym2.mem_toFinset.2 hv'),
        hv.map_loopless e he⟩⟩
    · obtain ⟨u, hu, rfl⟩ := mem_star.1 hf
      obtain ⟨e, he, hxe, rfl⟩ := mem_Z.1 hu
      refine ⟨e, he, mem_triEdges.2 ⟨fun v hv' => ?_, ?_⟩⟩
      · rcases Sym2.mem_iff.1 hv' with rfl | rfl
        · exact mem_insert_of_mem (Sym2.mem_toFinset.2 (Sym2.mem_map.2 ⟨x, hxe, rfl⟩))
        · exact mem_insert_self _ _
      · rw [Sym2.mk_isDiag_iff]
        exact fun h => z_notMem_map hv he (h ▸ Sym2.mem_map.2 ⟨x, hxe, rfl⟩)

/-- **`T ∪ H'` decomposes into triangles.** -/
theorem hasTriDecomp_T_union' : HasTriDecomp (D.T H ∪ D.H' H) := by
  classical
  have heq : D.T H ∪ D.H' H = famA' H D ∪ famB' H D ∪ famC' H D := by
    rw [famA'_eq hv]
    ext f
    simp only [T, famB', famC', mem_union, mem_biUnion, star, mem_image]
    constructor
    · intro h
      rcases h with ((((h | h) | h) | h) | h) | h
      · obtain ⟨x, hx, u, hu, rfl⟩ := h
        exact Or.inl (Or.inr ⟨x, hx, Or.inl ⟨u, Or.inl hu, rfl⟩⟩)
      · exact Or.inl (Or.inl (Or.inr h))
      · obtain ⟨x, hx, (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)⟩ := h
        · exact Or.inl (Or.inr ⟨x, hx, Or.inl ⟨u, Or.inr hu, rfl⟩⟩)
        · exact Or.inr ⟨x, hx, Or.inl ⟨u, hu, rfl⟩⟩
      · obtain ⟨x, hx, h⟩ := h
        exact Or.inl (Or.inr ⟨x, hx, Or.inr h⟩)
      · obtain ⟨x, hx, h⟩ := h
        exact Or.inr ⟨x, hx, Or.inr h⟩
      · exact Or.inl (Or.inl (Or.inl h))
    · intro h
      rcases h with ((h | h) | h) | h
      · exact Or.inr h
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h))))
      · obtain ⟨x, hx, (⟨u, (hu | hu), rfl⟩ | h)⟩ := h
        · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, u, hu, rfl⟩))))
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, Or.inl ⟨u, hu, rfl⟩⟩)))
        · exact Or.inl (Or.inl (Or.inr ⟨x, hx, h⟩))
      · obtain ⟨x, hx, (⟨u, hu, rfl⟩ | h)⟩ := h
        · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, Or.inr ⟨u, hu, rfl⟩⟩)))
        · exact Or.inl (Or.inr ⟨x, hx, h⟩)
  rw [heq]
  exact ((famA'_decomp hv).union (famB'_decomp hv) (famA'_famB' hv)).union (famC'_decomp hv)
    (disjoint_union_left.2 ⟨famA'_famC' hv, famB'_famC' hv⟩)

end Valid

end TData

end BKLOT
