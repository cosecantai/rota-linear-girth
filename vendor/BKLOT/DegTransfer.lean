/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegFacts

/-!
# Proposition 10.8(iii) of BKLOT, for triangles

For a vertex `v` of `P a` and classes `c, c'` other than its own, adding `D₂` changes
`d(v, P_b ∩ V_c) - d(v, P_b ∩ V_{c'})` by `-1` if `v = x` and `c = j₁ + 1`, by `+1` if `v = y` and
`c = j₁ + 1` (and symmetrically in `c'`), and by `0` otherwise. We state it without subtraction.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Theta

/-- **Proposition 10.8(iii)** for triangles. -/
theorem dg_D₂ {part : W → Fin 3} {P : ℕ → Finset W} {a b : ℕ} (hab : Disjoint (P a) (P b))
    {f : ℕ → W} {j₁ : Fin 3} {S : Finset ((KVert 3 × KVert 3) × ℕ)}
    (hf : IsEmb part (Pab P a b) S f) (hsub : S₂ j₁ ⊆ S) (v : W) (hv : v ∈ P a)
    (c c' : Fin 3) (hc : c ≠ part v) (hc' : c' ≠ part v) :
    dg ((Th (S₂ j₁)).image (Sym2.map f)) v (cls part (P b) c) +
        (if v = f j₁.val ∧ c = j₁ + 1 then 1 else 0) +
        (if v = f (3 + j₁.val) ∧ c' = j₁ + 1 then 1 else 0) =
      dg ((Th (S₂ j₁)).image (Sym2.map f)) v (cls part (P b) c') +
        (if v = f j₁.val ∧ c' = j₁ + 1 then 1 else 0) +
        (if v = f (3 + j₁.val) ∧ c = j₁ + 1 then 1 else 0) := by
  classical
  have hO : Ord (S₂ j₁) := ord_bl _ _
  have hinj := hf.mono hsub
  have hr₀ := root₀_mem_supp j₁
  have hr₁ := root₁_mem_supp j₁
  -- the two roots are distinct images
  have hxy : f j₁.val ≠ f (3 + j₁.val) := fun h => by
    have := hinj _ hr₀ _ hr₁ h
    omega
  by_cases hz : ∃ z ∈ supp (Th (S₂ j₁)), f z = v
  · obtain ⟨z, hz, rfl⟩ := hz
    rw [dg_image hinj hz, dg_image hinj hz]
    have hlab := hf.lab z (supp_mono (Th_mono hsub) hz)
    rcases supp_cases hz with ⟨w, rfl⟩ | ⟨p, hp, a', ha', rfl⟩
    · rw [ncnt_kv hO w _ _ (hf.mem_cls_b hab hsub c), ncnt_kv hO w _ _ (hf.mem_cls_b hab hsub c'),
        sum_filter_eq_single, sum_filter_eq_single,
        show (mult (S₂ j₁)).val = (dMG j₁).val from mult_zero_sub _]
      have hpw : part (f (kv w)) = w.2 := part_of_mem_cls (hlab w (glab_kv w))
      by_cases h0 : w = (0, j₁)
      · subst h0
        rw [kv_root₀] at hc hc' hpw ⊢
        rw [dMG_val_x, dMG_val_x]
        simp only [hxy, false_and, if_false, true_and, Nat.add_zero]
        rw [hpw] at hc hc'
        have := ind_x j₁ c c' hc hc'
        omega
      by_cases h1 : w = (1, j₁)
      · subst h1
        rw [kv_root₁] at hc hc' hpw ⊢
        rw [dMG_val_y, dMG_val_y]
        simp only [hxy.symm, false_and, if_false, true_and, Nat.add_zero]
        omega
      · have hne₀ : f (kv w) ≠ f j₁.val := fun h => h0 (kv_inj (by
          rw [kv_root₀]; exact hinj _ hz _ hr₀ h))
        have hne₁ : f (kv w) ≠ f (3 + j₁.val) := fun h => h1 (kv_inj (by
          rw [kv_root₁]; exact hinj _ hz _ hr₁ h))
        have hw2 : (w.1 : ℕ) ≠ 2 := by
          intro h2
          have := hlab w (glab_kv w)
          simp only [cell, Pab, if_pos h2] at this
          exact disjoint_left.1 hab hv (cls_subset _ _ _ this)
        have hw2' : w.1 ≠ 2 := fun h => hw2 (by rw [h]; rfl)
        rw [dMG_val_other j₁ w c hw2' h0 h1, dMG_val_other j₁ w c' hw2' h0 h1]
        simp [hne₀, hne₁]
    · -- a private vertex
      have hge := base_ge (k := 3) p.1 p.2
      have hne₀ : f (base p.1 p.2 + a'.val) ≠ f j₁.val := fun h => by
        have := hinj _ hz _ hr₀ h
        omega
      have hne₁ : f (base p.1 p.2 + a'.val) ≠ f (3 + j₁.val) := fun h => by
        have := hinj _ hz _ hr₁ h
        omega
      simp only [hne₀, hne₁, false_and, if_false, Nat.add_zero]
      rw [ncnt_base hO.ok hp ha' _ _ (hf.mem_cls_b hab hsub c),
        ncnt_base hO.ok hp ha' _ _ (hf.mem_cls_b hab hsub c')]
      -- the label of the vertex itself
      have hl := hlab _ (glab_base p.1 p.2 ha')
      have hpa : part (f (base p.1 p.2 + a'.val)) = (blab p.1 a').2 := part_of_mem_cls hl
      have hown : ((blab p.1 a').1 : ℕ) ≠ 2 := by
        intro h2
        simp only [cell, Pab, if_pos h2] at hl
        exact disjoint_left.1 hab hv (cls_subset _ _ _ hl)
      rw [hpa] at hc hc'
      have hcl : (blab p.1 a').2 = tcl p.1.1.2 p.1.2.2 a' := rfl
      rw [hcl] at hc hc'
      have hd := tmpl_other p.1.1.2 p.1.2.2 (hO p hp).ne a' ha' c c' hc hc'
      by_cases hs : same p.1 = true
      · -- one part only: no neighbour in `P b`
        have hpart : ∀ u : Fin 8, (blab p.1 u).1 = (blab p.1 a').1 := by
          intro u
          have : ∀ t, side (same p.1) t = 0 := fun t => by rw [hs]; rfl
          simp [blab, this]
        rw [filter_false_of_mem fun u _ h => hown (hpart u ▸ h.2.1),
          filter_false_of_mem fun u _ h => hown (hpart u ▸ h.2.1)]
      · have hs' : same p.1 = false := by simpa using hs
        have hbl : ∀ u : Fin 8, blab p.1 u =
            (if side false u = 0 then p.1.1.1 else p.1.2.1, tcl p.1.1.2 p.1.2.2 u) := by
          intro u; simp [blab, hs']
        -- the part of the other side
        set o : Fin 3 := if side false a' = 0 then p.1.2.1 else p.1.1.1 with ho
        have h2 : ∀ t : Fin 2, t = 0 ∨ t = 1 := by decide
        have hdiff : ∀ u : Fin 8, side false u ≠ side false a' → (blab p.1 u).1 = o := by
          intro u hu
          rw [hbl, ho]
          rcases h2 (side false u) with h | h <;> rcases h2 (side false a') with h' | h' <;>
            simp_all
        have hsame : ∀ u : Fin 8, side false u = side false a' →
            (blab p.1 u).1 = (blab p.1 a').1 := by
          intro u hu
          rw [hbl, hbl, hu]
        by_cases hob : (o : ℕ) = 2
        · -- the other side is in `P b`
          have key : ∀ (cc : Fin 3) (u : Fin 8), (s(a', u) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧
              (((blab p.1 u).1 : ℕ) = 2 ∧ (blab p.1 u).2 = cc)) ↔
              (s(a', u) ∈ tmpl false p.1.1.2 p.1.2.2 ∧ side false u ≠ side false a' ∧
                tcl p.1.1.2 p.1.2.2 u = cc) := by
            intro cc u
            rw [hs']
            constructor
            · rintro ⟨h0, hp2, hc2⟩
              exact ⟨h0, fun hu => hown (hsame u hu ▸ hp2), hc2⟩
            · rintro ⟨h0, h1, hc2⟩
              exact ⟨h0, by rw [hdiff u h1]; exact hob, hc2⟩
          rw [filter_congr fun u _ => key c u, filter_congr fun u _ => key c' u]
          exact hd
        · -- no vertex of `P b` in the block
          have hno : ∀ u : Fin 8, ((blab p.1 u).1 : ℕ) ≠ 2 := by
            intro u
            by_cases hu : side false u = side false a'
            · rw [hsame u hu]; exact hown
            · rw [hdiff u hu]; exact hob
          rw [filter_false_of_mem fun u _ h => hno u h.2.1,
            filter_false_of_mem fun u _ h => hno u h.2.1]
  · -- a vertex outside the copy
    push Not at hz
    rw [dg_image_out hz, dg_image_out hz]
    have hne₀ : v ≠ f j₁.val := fun h => hz _ hr₀ h.symm
    have hne₁ : v ≠ f (3 + j₁.val) := fun h => hz _ hr₁ h.symm
    simp [hne₀, hne₁]

end Theta

end BKLOT
