/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.AbsTri

/-!
# Stars over perfect matchings

If `M` is a perfect matching of a vertex set `P` and `c ∉ P`, then the star from `c` to `P`
together with `M` decomposes into the triangles `{c} ∪ e`, `e ∈ M`. This is the step used for each
vertex in the transformers of Lemma 6.1 of Barber–Kühn–Lo–Osthus–Taylor (for triangles the
perfect `K_{r-1}`-matchings there are perfect matchings).
-/

@[expose] public section

open Finset

namespace BKLOT

variable {α : Type*} [DecidableEq α]

/-- `M` is a perfect matching of `P`: its edges are non-loop pairs inside `P`, and every vertex of
`P` lies in exactly one of them. -/
def IsPM (M : Finset (Sym2 α)) (P : Finset α) : Prop :=
  (∀ e ∈ M, ¬ e.IsDiag ∧ ∀ v ∈ e, v ∈ P) ∧ ∀ u ∈ P, ∃! e, e ∈ M ∧ u ∈ e

/-- The star from `c` to `P`. -/
def star (c : α) (P : Finset α) : Finset (Sym2 α) := P.image fun u => s(c, u)

theorem mem_star {c : α} {P : Finset α} {e : Sym2 α} : e ∈ star c P ↔ ∃ u ∈ P, e = s(c, u) := by
  simp [star, eq_comm]

/-- The triangle on the centre `c` and the pair `e`. -/
def apex (c : α) (e : Sym2 α) : Finset α := insert c e.toFinset

theorem triEdges_apex {c : α} {u w : α} (hcu : c ≠ u) (hcw : c ≠ w) (huw : u ≠ w) :
    triEdges (apex c s(u, w)) = {s(c, u), s(c, w), s(u, w)} := by
  ext e
  induction e using Sym2.ind with
  | _ x y =>
    simp only [apex, Sym2.toFinset_mk_eq, mem_triEdges, Sym2.mem_iff, forall_eq_or_imp,
      forall_eq, mem_insert, mem_singleton, Sym2.mk_isDiag_iff, Sym2.eq_iff]
    constructor
    · rintro ⟨⟨hx, hy⟩, hxy⟩
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;> simp_all
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
        simp_all [eq_comm]

theorem card_apex {c : α} {e : Sym2 α} (he : ¬ e.IsDiag) (hc : c ∉ e) : (apex c e).card = 3 := by
  induction e using Sym2.ind with
  | _ u w =>
    have huw : u ≠ w := by simpa using he
    have hcu : c ≠ u := fun h => hc (h ▸ Sym2.mem_mk_left _ _)
    have hcw : c ≠ w := fun h => hc (h ▸ Sym2.mem_mk_right _ _)
    rw [apex, Sym2.toFinset_mk_eq, card_insert_of_notMem (by simp [hcu, hcw]),
      card_pair huw]

/-- **Star over a perfect matching.** -/
theorem hasTriDecomp_star_union {c : α} {P : Finset α} {M : Finset (Sym2 α)} (hcP : c ∉ P)
    (hM : IsPM M P) : HasTriDecomp (star c P ∪ M) := by
  classical
  obtain ⟨hMe, hMu⟩ := hM
  have hcM : ∀ e ∈ M, c ∉ e := fun e he hc => hcP ((hMe e he).2 c hc)
  have heq : star c P ∪ M = M.biUnion fun e => triEdges (apex c e) := by
    ext f
    simp only [mem_union, mem_biUnion]
    constructor
    · rintro (hf | hf)
      · obtain ⟨u, hu, rfl⟩ := mem_star.1 hf
        obtain ⟨e, ⟨he, hue⟩, -⟩ := hMu u hu
        refine ⟨e, he, mem_triEdges.2 ⟨?_, ?_⟩⟩
        · intro v hv
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact mem_insert_self _ _
          · exact mem_insert_of_mem (Sym2.mem_toFinset.2 hue)
        · intro hd
          rw [Sym2.mk_isDiag_iff] at hd
          exact hcP (hd ▸ hu)
      · refine ⟨f, hf, mem_triEdges.2 ⟨fun v hv => mem_insert_of_mem (Sym2.mem_toFinset.2 hv),
          (hMe f hf).1⟩⟩
    · rintro ⟨e, he, hf⟩
      induction e using Sym2.ind with
      | _ u w =>
        have huw : u ≠ w := by simpa using (hMe _ he).1
        have hcu : c ≠ u := fun h => hcM _ he (h ▸ Sym2.mem_mk_left _ _)
        have hcw : c ≠ w := fun h => hcM _ he (h ▸ Sym2.mem_mk_right _ _)
        rw [triEdges_apex hcu hcw huw, mem_insert, mem_insert, mem_singleton] at hf
        rcases hf with rfl | rfl | rfl
        · exact Or.inl (mem_star.2 ⟨u, (hMe _ he).2 u (Sym2.mem_mk_left _ _), rfl⟩)
        · exact Or.inl (mem_star.2 ⟨w, (hMe _ he).2 w (Sym2.mem_mk_right _ _), rfl⟩)
        · exact Or.inr he
  rw [heq]
  refine HasTriDecomp.biUnion (fun e he => hasTriDecomp_triangle (card_apex (hMe e he).1
    (hcM e he))) ?_
  intro e he e' he' hne
  refine disjoint_left.2 fun f hf hf' => hne ?_
  rw [mem_triEdges] at hf hf'
  -- an edge of both triangles avoids `c` only if it is `e = e'`; otherwise it contains `c` and a
  -- common vertex of `e` and `e'`
  induction f using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa using hf.2
    have hx := hf.1 x (Sym2.mem_mk_left _ _)
    have hy := hf.1 y (Sym2.mem_mk_right _ _)
    have hx' := hf'.1 x (Sym2.mem_mk_left _ _)
    have hy' := hf'.1 y (Sym2.mem_mk_right _ _)
    simp only [apex, mem_insert, Sym2.mem_toFinset] at hx hy hx' hy'
    -- some endpoint is not `c`; it lies in both `e` and `e'`
    obtain ⟨v, hve, hve'⟩ : ∃ v, v ∈ e ∧ v ∈ e' := by
      by_cases hxc : x = c
      · subst hxc
        exact ⟨y, hy.resolve_left (Ne.symm hxy), hy'.resolve_left (Ne.symm hxy)⟩
      · exact ⟨x, hx.resolve_left hxc, hx'.resolve_left hxc⟩
    have hvP : v ∈ P := (hMe e he).2 v hve
    exact (hMu v hvP).unique ⟨he, hve⟩ ⟨he', hve'⟩

end BKLOT
