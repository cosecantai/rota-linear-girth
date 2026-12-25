/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegBalanceAux

/-!
# Local balance of `θ(D_{x,y})` (Proposition 10.8(ii) of BKLOT, for triangles)

In a copy `D₁` of `θ(D_{x,y})` (every edge of `K₃(3)` once), every vertex of the part `P a` or `P b`
has as many neighbours in the two cells of its own part of the classes other than its own: a vertex
of `K₃(3)` labelled `P a` has two (one in `W¹`, one in `W²`), one labelled `P b` has one, and a
private vertex has one in each class among the neighbours on its side, or among all its neighbours
if both sides of its block are labelled by the same part.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Theta

/-- The part labelling a vertex of `K₃(3)`. -/
def hp (a b : ℕ) (u : KVert 3) : ℕ := if (u.1 : ℕ) = 2 then b else a

theorem IsEmb.mem_cls_i {part : W → Fin 3} {P : ℕ → Finset W} {a b : ℕ}
    (hab : Disjoint (P a) (P b)) {S₀ : Finset ((KVert 3 × KVert 3) × ℕ)} {f : ℕ → W}
    (hf : IsEmb part (Pab P a b) S₀ f) {S : Finset ((KVert 3 × KVert 3) × ℕ)} (hS : S ⊆ S₀)
    {i : ℕ} (hi : i = a ∨ i = b) (c : Fin 3) :
    ∀ y ∈ supp (Th S), ∀ v : KVert 3, glab (k := 3) y = some v →
      (f y ∈ cls part (P i) c ↔ hp a b v = i ∧ v.2 = c) := by
  intro y hy v hv
  have hfy := hf.lab y (supp_mono (Th_mono hS) hy) v hv
  have hfy' : f y ∈ cls part (P (hp a b v)) v.2 := by
    simpa only [cell, Pab, hp, apply_ite P] using hfy
  constructor
  · intro h
    refine ⟨?_, (part_of_mem_cls hfy').symm.trans (part_of_mem_cls h)⟩
    by_contra hne
    have hpv : hp a b v = a ∨ hp a b v = b := by unfold hp; split_ifs <;> simp
    have : Disjoint (P (hp a b v)) (P i) := by
      rcases hpv with h1 | h1 <;> rcases hi with h2 | h2 <;> rw [h1, h2] at hne ⊢
      · exact absurd rfl hne
      · exact hab
      · exact hab.symm
      · exact absurd rfl hne
    exact disjoint_left.1 this (cls_subset _ _ _ hfy') (cls_subset _ _ _ h)
  · rintro ⟨h1, rfl⟩
    rwa [h1] at hfy'

/-- **Proposition 10.8(ii)** for triangles. -/
theorem dg_D₁_local {part : W → Fin 3} {P : ℕ → Finset W} {a b : ℕ} (hab : Disjoint (P a) (P b))
    {S : Finset ((KVert 3 × KVert 3) × ℕ)} (hO : Ord S)
    (hval : ∀ w u : KVert 3, w.2 ≠ u.2 → (mult S).val w u = 1) {f : ℕ → W}
    (hf : IsEmb part (Pab P a b) S f) {i : ℕ} (hi : i = a ∨ i = b) (v : W) (hv : v ∈ P i)
    (c c' : Fin 3) (hc : c ≠ part v) (hc' : c' ≠ part v) :
    dg ((Th S).image (Sym2.map f)) v (cls part (P i) c) =
      dg ((Th S).image (Sym2.map f)) v (cls part (P i) c') := by
  classical
  have key : ∀ t j j' : Fin 3, j ≠ t → j' ≠ t → (j = t + 1 ∧ j' = t + 2) ∨
      (j = t + 2 ∧ j' = t + 1) ∨ j = j' := by decide
  by_cases hz : ∃ z ∈ supp (Th S), f z = v
  · obtain ⟨z, hz, rfl⟩ := hz
    rw [dg_image hf.inj hz, dg_image hf.inj hz]
    have hlab := hf.lab z hz
    -- the own label is labelled by `P i`
    have hown : ∀ u, glab (k := 3) z = some u → hp a b u = i ∧ u.2 = part (f z) :=
      fun u hu => ((hf.mem_cls_i hab le_rfl hi (part (f z))) z hz u hu).1
        (mem_filter.2 ⟨hv, rfl⟩)
    rcases supp_cases hz with ⟨w, rfl⟩ | ⟨p, hp', a', ha', rfl⟩
    · obtain ⟨-, hw2⟩ := hown w (glab_kv w)
      rw [ncnt_kv hO w _ _ (hf.mem_cls_i hab le_rfl hi c),
        ncnt_kv hO w _ _ (hf.mem_cls_i hab le_rfl hi c')]
      rw [sum_congr rfl fun u hu => hval w u (by
          rw [(mem_filter.1 hu).2.2, hw2]; exact Ne.symm hc),
        sum_congr rfl fun u hu => hval w u (by
          rw [(mem_filter.1 hu).2.2, hw2]; exact Ne.symm hc')]
      simp only [sum_const, smul_eq_mul, Nat.mul_one]
      refine card_bij (fun u _ => (u.1, c')) (fun u hu => ?_) (fun u hu u' hu' h => ?_)
        (fun u hu => ?_)
      · obtain ⟨-, h1, -⟩ := mem_filter.1 hu
        exact mem_filter.2 ⟨mem_univ _, h1, rfl⟩
      · obtain ⟨-, -, h2⟩ := mem_filter.1 hu
        obtain ⟨-, -, h2'⟩ := mem_filter.1 hu'
        exact Prod.ext (Prod.mk.inj h).1 (h2.trans h2'.symm)
      · obtain ⟨-, h1, h2⟩ := mem_filter.1 hu
        exact ⟨(u.1, c), mem_filter.2 ⟨mem_univ _, h1, rfl⟩, Prod.ext rfl h2.symm⟩
    · obtain ⟨hpi, hpc⟩ := hown _ (glab_base p.1 p.2 ha')
      rw [ncnt_base hO.ok hp' ha' _ _ (hf.mem_cls_i hab le_rfl hi c),
        ncnt_base hO.ok hp' ha' _ _ (hf.mem_cls_i hab le_rfl hi c')]
      have hct : (blab p.1 a').2 = tcl p.1.1.2 p.1.2.2 a' := rfl
      rw [← hpc, hct] at hc hc'
      -- the part labelling a local vertex depends on its side only
      set hpK : Fin 3 → ℕ := fun x => if (x : ℕ) = 2 then b else a with hpKd
      have hhp : ∀ u : Fin 8, hp a b (blab p.1 u) =
          if side (same p.1) u = 0 then hpK p.1.1.1 else hpK p.1.2.1 := by
        intro u
        simp only [hp, blab, hpKd]
        split_ifs <;> rfl
      by_cases hE : hpK p.1.1.1 = hpK p.1.2.1
      · -- both sides labelled by the same part
        have hall : ∀ u : Fin 8, hp a b (blab p.1 u) = i := by
          intro u
          rw [← hpi, hhp, hhp]
          split_ifs <;> simp [hE]
        have e1 : ∀ cc : Fin 3, (univ.filter fun u : Fin 8 =>
            s(a', u) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧ (hp a b (blab p.1 u) = i ∧
              (blab p.1 u).2 = cc)) = univ.filter fun u : Fin 8 =>
            s(a', u) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧ tcl p.1.1.2 p.1.2.2 u = cc :=
          fun cc => filter_congr fun u _ => and_congr_right' ⟨fun h => h.2, fun h => ⟨hall u, h⟩⟩
        rw [e1, e1]
        have hd := tmpl_div (same p.1) _ _ (hO p hp').ne a' ha'
        rcases key _ c c' hc hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
        · exact hd
        · exact hd.symm
        · rfl
      · -- two parts: the neighbours in `P i` are those on the same side
        have hne : p.1.1.1 ≠ p.1.2.1 := fun h => hE (by rw [h])
        have hs' : same p.1 = false := by simp [same, hne]
        have hsd : ∀ u : Fin 8, hp a b (blab p.1 u) = i ↔ side false u = side false a' := by
          intro u
          rw [← hpi, hhp, hhp, hs']
          have h2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
          rcases h2 (side false u) with h | h <;> rcases h2 (side false a') with h' | h' <;>
            simp [h, h', hE, Ne.symm hE]
        have e1 : ∀ cc : Fin 3, (univ.filter fun u : Fin 8 =>
            s(a', u) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧ (hp a b (blab p.1 u) = i ∧
              (blab p.1 u).2 = cc)) = univ.filter fun u : Fin 8 =>
            s(a', u) ∈ tmpl false p.1.1.2 p.1.2.2 ∧ side false u = side false a' ∧
              tcl p.1.1.2 p.1.2.2 u = cc := by
          intro cc
          refine filter_congr fun u _ => ?_
          rw [hs', hsd u]
          rfl
        rw [e1, e1]
        have hd := tmpl_loc false _ _ (hO p hp').ne a' ha'
        rcases key _ c c' hc hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
        · exact hd
        · exact hd.symm
        · rfl
  · push Not at hz
    rw [dg_image_out hz, dg_image_out hz]

end Theta

end BKLOT
