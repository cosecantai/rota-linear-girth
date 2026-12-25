/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegTmpl
public import BKLOT.DegMG
public import BKLOT.ThetaHost

/-!
# The gadget `θ(D_{x,y})` on `ℕ`, with its roots first

`θ(D_{x,y})` is `Th` of the blocks of `K₃(3)` (one block per edge), relabelled by `tau j₁` so that
the roots `x = w¹_{j₁}` and `y = w²_{j₁}` are the vertices `0` and `1`; all the private vertices
(from `9` on) are fixed. The relabelled edge set `gD j₁ S` has back-degeneracy `2`: the other
vertices of `K₃(3)` are below `9` and have only private neighbours, and a private vertex has at
most two neighbours.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace Theta

variable {k : ℕ}

/-- The other endpoint of an edge at a vertex of `K₃(k)` is private. -/
theorem private_of_kv {S : Finset ((KVert k × KVert k) × ℕ)} {u v : ℕ} (h : s(u, v) ∈ Th S)
    (hv : v < 3 * k) : 3 * k ≤ u := by
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 h
  obtain ⟨a, b, hab, hz⟩ := mem_blk.1 hz
  have hbig := tmpl_big _ _ _ a b hab
  have hge := base_ge p.1 p.2
  have ha := loc_small_or p.1 p.2 a
  have hb := loc_small_or p.1 p.2 b
  rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; rw [h2] at hv; omega
  · rw [h1]; rw [h2] at hv; omega

/-- A private vertex has at most two neighbours. -/
theorem card_nbrs_private {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ok S) {v : ℕ}
    (hv : 3 * k ≤ v) (T : Finset ℕ) (hT : ∀ u ∈ T, s(u, v) ∈ Th S) : #T ≤ 2 := by
  rcases T.eq_empty_or_nonempty with rfl | ⟨u₀, hu₀⟩
  · simp
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 (hT u₀ hu₀)
  obtain ⟨a, b, hab, hz⟩ := mem_blk.1 hz
  obtain ⟨c, hc, hvc⟩ : ∃ c : Fin 8, 2 ≤ c.val ∧ v = base p.1 p.2 + c.val := by
    have ha := loc_small_or p.1 p.2 a
    have hb := loc_small_or p.1 p.2 b
    rcases Sym2.eq_iff.1 hz with ⟨-, h2⟩ | ⟨-, h2⟩
    · rcases hb with ⟨-, hb⟩ | ⟨hb1, hb⟩
      · omega
      · exact ⟨b, hb1, h2.trans hb⟩
    · rcases ha with ⟨-, ha⟩ | ⟨ha1, ha⟩
      · omega
      · exact ⟨a, ha1, h2.trans ha⟩
  calc #T ≤ #((univ.filter fun b => s(c, b) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2).image
        (loc p.1 p.2)) := by
        refine card_le_card fun u hu => ?_
        have h := hT u hu
        rw [hvc] at h
        obtain ⟨-, u', hu', rfl⟩ := edge_block hc h
        exact mem_image.2 ⟨u', mem_filter.2 ⟨mem_univ _, hu'⟩, rfl⟩
    _ ≤ _ := card_image_le
    _ ≤ 2 := tmpl_deg_le _ _ _ (hS p hp) c hc

/-- The edges of `θ(D)` for blocks `S` of `K₃(3)`, with the roots moved to `0` and `1`. -/
def gD (j₁ : Fin 3) (S : Finset ((KVert 3 × KVert 3) × ℕ)) : Finset (Sym2 ℕ) :=
  (Th S).image (Sym2.map (tau j₁))

theorem map_tau_symm (j₁ : Fin 3) (u v : ℕ) :
    Sym2.map (tau j₁) s((tau j₁).symm u, (tau j₁).symm v) = s(u, v) := by
  simp [Sym2.map_mk]

theorem mem_gD {j₁ : Fin 3} {S : Finset ((KVert 3 × KVert 3) × ℕ)} {u v : ℕ} :
    s(u, v) ∈ gD j₁ S ↔ s((tau j₁).symm u, (tau j₁).symm v) ∈ Th S := by
  rw [gD, ← map_tau_symm j₁ u v, (Sym2.map.injective (tau j₁).injective).mem_finset_image]

theorem natDegen_gD {j₁ : Fin 3} {S : Finset ((KVert 3 × KVert 3) × ℕ)} (hS : Ok S) :
    NatDegen 2 (gD j₁ S) := by
  intro v
  by_cases hv : v < 9
  · have hemp : backNbrs (gD j₁ S) v = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      obtain ⟨huv, h⟩ := mem_backNbrs.1 hu
      rw [mem_gD] at h
      have h1 : 3 * 3 ≤ (tau j₁).symm u := private_of_kv h (tau_symm_lt j₁ hv)
      have h2 : u = (tau j₁).symm u :=
        (Equiv.apply_symm_apply _ u).symm.trans (tau_ge j₁ (by omega))
      omega
    rw [hemp]
    simp
  · push Not at hv
    calc #(backNbrs (gD j₁ S) v) = #((backNbrs (gD j₁ S) v).image (tau j₁).symm) :=
          (card_image_of_injective _ (tau j₁).symm.injective).symm
      _ ≤ 2 := card_nbrs_private (k := 3) hS (v := v) (by omega) _ fun u hu => by
          obtain ⟨u', hu', rfl⟩ := mem_image.1 hu
          have h := (mem_backNbrs.1 hu').2
          rw [mem_gD, tau_symm_ge j₁ hv] at h
          exact h

theorem touches_gD (j₁ : Fin 3) {S : Finset ((KVert 3 × KVert 3) × ℕ)} :
    Touches 2 (gD j₁ S) := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  obtain ⟨p, -, a, ha, x, rfl⟩ := exists_private he'
  have hge := base_ge (k := 3) p.1 p.2
  refine ⟨base p.1 p.2 + a.val, ?_, ?_⟩
  · rw [Sym2.map_mk, tau_ge j₁ (x := base p.1 p.2 + a.val) (by omega)]
    exact Sym2.mem_mk_right _ _
  · omega

theorem loopless_gD (j₁ : Fin 3) {S : Finset ((KVert 3 × KVert 3) × ℕ)} (hS : Ok S) :
    ∀ e ∈ gD j₁ S, ¬ e.IsDiag := by
  intro e he
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  rw [Sym2.isDiag_map (tau j₁).injective]
  exact loopless_Th hS e' he'

theorem supp_gD (j₁ : Fin 3) (S : Finset ((KVert 3 × KVert 3) × ℕ)) :
    supp (gD j₁ S) = (supp (Th S)).image (tau j₁) := by
  ext v
  simp only [mem_supp, mem_image, gD]
  constructor
  · rintro ⟨e, ⟨e', he', rfl⟩, hv⟩
    obtain ⟨w, hw, rfl⟩ := Sym2.mem_map.1 hv
    exact ⟨w, ⟨e', he', hw⟩, rfl⟩
  · rintro ⟨w, ⟨e', he', hw⟩, rfl⟩
    exact ⟨_, ⟨e', he', rfl⟩, Sym2.mem_map.2 ⟨w, hw, rfl⟩⟩

theorem card_supp_gD (j₁ : Fin 3) (S : Finset ((KVert 3 × KVert 3) × ℕ)) :
    #(supp (gD j₁ S)) ≤ #(supp (Th S)) := by
  rw [supp_gD]
  exact card_image_le

end Theta

end BKLOT
