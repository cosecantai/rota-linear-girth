/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegTransfer
public import BKLOT.RoutingMain

/-!
# Auxiliary facts for the degree balancing graph

* A copy of `θ(D)` for the parts `a, b` lives in `P a ∪ P b`, so it gives no neighbours to a
  vertex outside these parts, nor inside a set avoiding them.
* The unit decomposition of Proposition 10.6 for an arbitrary set of used units.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- **Proposition 10.6, the decomposition**, for any set `U` of used units. -/
theorem hasTriDecomp_sdiff_units' {ℓ : ℕ} (U : Finset ℕ) (hU : U ⊆ range ℓ)
    (Q Y : ℕ → Finset (Sym2 W))
    (hQd : ∀ s < ℓ, ∀ s' < ℓ, s ≠ s' → Disjoint (Q s) (Q s'))
    (hYQ : ∀ s ∈ U, Y s ⊆ Q s)
    (hQ : ∀ s < ℓ, HasTriDecomp (Q s)) (hQY : ∀ s ∈ U, HasTriDecomp (Q s \ Y s)) :
    U.biUnion Y ⊆ (range ℓ).biUnion Q ∧
      HasTriDecomp ((range ℓ).biUnion Q \ U.biUnion Y) := by
  classical
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨s, hs, hz⟩ := mem_biUnion.1 hz
    exact mem_biUnion.2 ⟨s, hU hs, hYQ s hs hz⟩
  have hset : (range ℓ).biUnion Q \ U.biUnion Y =
      (range ℓ).biUnion fun s => if s ∈ U then Q s \ Y s else Q s := by
    ext z
    simp only [mem_sdiff, mem_biUnion, mem_range, not_exists, not_and]
    constructor
    · rintro ⟨⟨s, hs, hz⟩, hY⟩
      refine ⟨s, hs, ?_⟩
      split_ifs with h
      · exact mem_sdiff.2 ⟨hz, hY s h⟩
      · exact hz
    · rintro ⟨s, hs, hz⟩
      have hzQ : z ∈ Q s := by
        split_ifs at hz
        · exact (mem_sdiff.1 hz).1
        · exact hz
      refine ⟨⟨s, hs, hzQ⟩, fun s' hs' hzY => ?_⟩
      have hs'ℓ := mem_range.1 (hU hs')
      have hss : s' = s := by
        by_contra hne
        exact disjoint_left.1 (hQd s' hs'ℓ s hs hne) (hYQ s' hs' hzY) hzQ
      subst hss
      rw [if_pos hs'] at hz
      exact (mem_sdiff.1 hz).2 hzY
  rw [hset]
  refine HasTriDecomp.biUnion (fun s hs => ?_) (fun s hs s' hs' hne => ?_)
  · have hs := mem_range.1 hs
    split_ifs with h
    · exact hQY s h
    · exact hQ s hs
  · have hs := mem_range.1 (mem_coe.1 hs)
    have hs' := mem_range.1 (mem_coe.1 hs')
    have hsub : ∀ t, (if t ∈ U then Q t \ Y t else Q t) ⊆ Q t := fun t => by
      split_ifs
      · exact sdiff_subset
      · exact le_rfl
    exact (hQd s hs s' hs' hne).mono (hsub s) (hsub s')

namespace Theta

/-- The vertices of a copy of `θ(D)` lie in its two parts. -/
theorem IsEmb.mem_parts {part : W → Fin 3} {P : ℕ → Finset W} {a b : ℕ}
    {S : Finset ((KVert 3 × KVert 3) × ℕ)} {f : ℕ → W} (hf : IsEmb part (Pab P a b) S f)
    {z : ℕ} (hz : z ∈ supp (Th S)) : f z ∈ P a ∨ f z ∈ P b := by
  obtain ⟨u, hu⟩ := glab_some hz
  have h := hf.lab z hz u hu
  simp only [cell, Pab] at h
  split_ifs at h
  · exact Or.inr (cls_subset _ _ _ h)
  · exact Or.inl (cls_subset _ _ _ h)

/-- A copy of `θ(D)` gives no neighbours to a vertex outside its parts, nor inside a set avoiding
them. -/
theorem dg_D_zero {part : W → Fin 3} {P : ℕ → Finset W} {a b : ℕ}
    {S S' : Finset ((KVert 3 × KVert 3) × ℕ)} {f : ℕ → W} (hf : IsEmb part (Pab P a b) S f)
    (hS' : S' ⊆ S) (v : W) (T : Finset W)
    (h : (v ∉ P a ∧ v ∉ P b) ∨ ∀ y ∈ T, y ∉ P a ∧ y ∉ P b) :
    dg ((Th S').image (Sym2.map f)) v T = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => ?_)
  obtain ⟨hyT, hvy⟩ := mem_nbIn.1 hy
  obtain ⟨e, he, hev⟩ := mem_image.1 hvy
  induction e using Sym2.ind with
  | _ p r =>
    rw [Sym2.map_mk] at hev
    have hp := hf.mem_parts (supp_mono (Th_mono hS') (mem_supp.2 ⟨_, he, Sym2.mem_mk_left _ _⟩))
    have hr := hf.mem_parts (supp_mono (Th_mono hS') (mem_supp.2 ⟨_, he, Sym2.mem_mk_right _ _⟩))
    have hvp : v = f p ∨ v = f r := by
      rcases Sym2.eq_iff.1 hev with ⟨h1, -⟩ | ⟨-, h2⟩
      · exact Or.inl h1.symm
      · exact Or.inr h2.symm
    have hyp : y = f p ∨ y = f r := by
      rcases Sym2.eq_iff.1 hev with ⟨-, h2⟩ | ⟨h1, -⟩
      · exact Or.inr h2.symm
      · exact Or.inl h1.symm
    rcases h with ⟨hva, hvb⟩ | hT
    · rcases hvp with rfl | rfl
      · rcases hp with h | h
        · exact hva h
        · exact hvb h
      · rcases hr with h | h
        · exact hva h
        · exact hvb h
    · obtain ⟨hya, hyb⟩ := hT y hyT
      rcases hyp with rfl | rfl
      · rcases hp with h | h
        · exact hya h
        · exact hyb h
      · rcases hr with h | h
        · exact hya h
        · exact hyb h

end Theta

end BKLOT
