/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegIndex

/-!
# The transfers needed to balance a graph (Lemma 10.9 of BKLOT, for triangles)

For a graph `H`, parts `a < b` and a class `j`, a vertex `v` of the cell `P a ∩ V_j` has surplus
`d_H(v, P_b ∩ V_{j+1}) - d_H(v, P_b ∩ V_{j+2})` or the opposite deficit. If the two cells of `P b`
receive the same number of edges from the cell (Q2) and the imbalances are at most `D` (Q3), the
routing lemma gives a set of ordered rook edges of the cell along which to transfer.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The surplus of `v` for the parts `a, b` and the class `j`. -/
def surF (part : W → Fin 3) (P : ℕ → Finset W) (H : Finset (Sym2 W)) (a b : ℕ) (j : Fin 3)
    (v : W) : ℕ :=
  if v ∈ cls part (P a) j then
    dg H v (cls part (P b) (j + 1)) - dg H v (cls part (P b) (j + 2)) else 0

/-- The deficit of `v` for the parts `a, b` and the class `j`. -/
def dfcF (part : W → Fin 3) (P : ℕ → Finset W) (H : Finset (Sym2 W)) (a b : ℕ) (j : Fin 3)
    (v : W) : ℕ :=
  if v ∈ cls part (P a) j then
    dg H v (cls part (P b) (j + 2)) - dg H v (cls part (P b) (j + 1)) else 0

theorem surF_dfcF (part : W → Fin 3) (P : ℕ → Finset W) (H : Finset (Sym2 W)) (a b : ℕ)
    (j : Fin 3) {v : W} (hv : v ∈ cls part (P a) j) :
    dg H v (cls part (P b) (j + 1)) + dfcF part P H a b j v =
      dg H v (cls part (P b) (j + 2)) + surF part P H a b j v := by
  simp only [surF, dfcF, if_pos hv]
  omega

theorem ne_add_one : ∀ j : Fin 3, j + 1 ≠ j := by decide

theorem ne_add_two : ∀ j : Fin 3, j + 2 ≠ j := by decide

/-- **Lemma 10.9, the transfers.** -/
theorem exists_routings (part : W → Fin 3) (P : ℕ → Finset W) {k q c₀ cm D θr : ℕ} (w₀ : W)
    (hq : 0 < q) (hθr : 0 < θr)
    (hc₀ : ∀ a < k, ∀ j : Fin 3, c₀ ≤ #(cls part (P a) j))
    (hcm : ∀ a < k, ∀ j : Fin 3, #(cls part (P a) j) ≤ cm)
    (hroomr : 2 * (θr + 3 + D * 3) + 2 * (cm * D) * 3 ^ 2 / θr + 3 < c₀ / q ^ 2 - 2)
    (H : Finset (Sym2 W))
    (hQ2 : ∀ a < k, ∀ b < k, a < b → ∀ j c c' : Fin 3, c ≠ j → c' ≠ j →
      eAB H (cls part (P a) j) (cls part (P b) c) = eAB H (cls part (P a) j) (cls part (P b) c'))
    (hQ3 : ∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin 3, c ≠ part v → c' ≠ part v →
      dg H v (cls part (P b) c) ≤ dg H v (cls part (P b) c') + D) :
    ∃ E : ℕ → ℕ → Fin 3 → Finset (W × W), ∀ a < k, ∀ b < k, a < b → ∀ j : Fin 3,
      (∀ e ∈ E a b j, rookAdj (cls part (P a) j) q e.1 e.2) ∧
      ∀ v, #((E a b j).filter fun e => e.1 = v) + dfcF part P H a b j v =
        #((E a b j).filter fun e => e.2 = v) + surF part P H a b j v := by
  classical
  have hE : ∀ (a b : ℕ) (j : Fin 3), ∃ E : Finset (W × W), a < k → b < k → a < b →
      (∀ e ∈ E, rookAdj (cls part (P a) j) q e.1 e.2) ∧
      ∀ v, #(E.filter fun e => e.1 = v) + dfcF part P H a b j v =
        #(E.filter fun e => e.2 = v) + surF part P H a b j v := by
    intro a b j
    by_cases h : a < k ∧ b < k ∧ a < b
    · obtain ⟨ha, hb, hab⟩ := h
      have hpv : ∀ v ∈ (cls part (P a) j), part v = j := fun v hv => part_of_mem_cls hv
      have hsum : ∑ v ∈ (cls part (P a) j), surF part P H a b j v = ∑ v ∈ (cls part (P a) j), dfcF part P H a b j v := by
        have h1 := sum_congr rfl fun v hv => surF_dfcF part P H a b j (v := v) hv
        rw [sum_add_distrib, sum_add_distrib, ← eAB_eq_sum, ← eAB_eq_sum,
          hQ2 a ha b hb hab j (j + 1) (j + 2) (ne_add_one j) (ne_add_two j)] at h1
        omega
      have hF : ∀ v, surF part P H a b j v + dfcF part P H a b j v ≤ D := by
        intro v
        by_cases hv : v ∈ (cls part (P a) j)
        · have hvP : v ∈ P a := cls_subset _ _ _ hv
          have h1 := hQ3 a ha b hb hab v hvP (j + 1) (j + 2) (by rw [hpv v hv]; exact ne_add_one j)
            (by rw [hpv v hv]; exact ne_add_two j)
          have h2 := hQ3 a ha b hb hab v hvP (j + 2) (j + 1) (by rw [hpv v hv]; exact ne_add_two j)
            (by rw [hpv v hv]; exact ne_add_one j)
          simp only [surF, dfcF, if_pos hv]
          omega
        · simp [surF, dfcF, hv]
      have hsur_le : ∑ v ∈ (cls part (P a) j), surF part P H a b j v ≤ cm * D := by
        calc ∑ v ∈ (cls part (P a) j), surF part P H a b j v ≤ ∑ _v ∈ (cls part (P a) j), D :=
              sum_le_sum fun v _ => (Nat.le_add_right _ _).trans (hF v)
          _ = #(cls part (P a) j) * D := by rw [sum_const, smul_eq_mul]
          _ ≤ cm * D := Nat.mul_le_mul_right _ (hcm a ha j)
      have hroom : 2 * (θr + 3 + D * 3) + 2 * (∑ v ∈ (cls part (P a) j), surF part P H a b j v) * 3 ^ 2 / θr + 3 <
          #(cls part (P a) j) / q ^ 2 - 2 := by
        have h1 : 2 * (∑ v ∈ (cls part (P a) j), surF part P H a b j v) * 3 ^ 2 / θr ≤ 2 * (cm * D) * 3 ^ 2 / θr :=
          Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hsur_le))
        have h2 : c₀ / q ^ 2 ≤ #(cls part (P a) j) / q ^ 2 := Nat.div_le_div_right (hc₀ a ha j)
        omega
      obtain ⟨E, hE1, hE2⟩ := exists_routing (cls part (P a) j) hq (surF part P H a b j) (dfcF part P H a b j) w₀
        (fun v hv => by
          by_contra hn
          simp [surF, hn] at hv)
        (fun v hv => by
          by_contra hn
          simp [dfcF, hn] at hv)
        (fun v => by
          by_cases hv : v ∈ (cls part (P a) j)
          · simp only [surF, dfcF, if_pos hv]; omega
          · simp [surF, dfcF, hv])
        hsum hθr hF hroom
      exact ⟨E, fun _ _ _ => ⟨fun e he => by
        obtain ⟨h1, h2, h3, h4⟩ := hE1 e he
        exact ⟨h1, h2, h3, h4⟩, hE2⟩⟩
    · exact ⟨∅, fun ha hb hab => absurd ⟨ha, hb, hab⟩ h⟩
  choose E hE using hE
  exact ⟨E, fun a ha b hb hab j => hE a b j ha hb hab⟩

end BKLOT
