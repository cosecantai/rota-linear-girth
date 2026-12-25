/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Partition71
public import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Partition sequences (towards Lemma 7.2 of BKLOT)

Iterating Proposition 7.1 (`BKLOT.exists_kpartition`), the vertex set of a tripartite graph with
`n` vertices in each class is refined `ℓ` times: the parts of level `q` are indexed by `i < k^q`,
and part `i` of level `q` splits into the parts `k i + r`, `r < k`, of level `q + 1`. Every part of
level `q` has the same number `N` of vertices in each class, with `|N - n/k^q| ≤ 2`, and every split
is an equitable split in which each vertex of the part keeps its proportional share of neighbours
in each class, up to `θ_q N`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem card_eq_three_mul {part : W → Fin 3} {X : Finset W} {N : ℕ}
    (hX : ∀ j, #(cls part X j) = N) : #X = 3 * N := by
  rw [card_eq_sum_card_fiberwise (f := part) (t := univ) (fun _ _ => mem_univ _)]
  simp only [cls] at hX
  simp [hX]

theorem getD_eqSizes_mem {N k r : ℕ} (hk : 0 < k) (hr : r < k) :
    (eqSizes N k).getD r 0 = N / k ∨ (eqSizes N k).getD r 0 = N / k + 1 := by
  rw [List.getD_eq_getElem _ _ (by rw [eqSizes_length N hk]; exact hr)]
  exact mem_eqSizes (List.getElem_mem _)

/-- The size of a child is within `2` of `n/k^(q+1)` when the size of its parent is within `2` of
`n/k^q`. -/
theorem child_size_bounds {n k q N c : ℕ} (hk : 2 ≤ k)
    (h1 : (n : ℝ) / k ^ q - 2 ≤ N) (h2 : (N : ℝ) ≤ n / k ^ q + 2)
    (hc : c = N / k ∨ c = N / k + 1) :
    (n : ℝ) / k ^ (q + 1) - 2 ≤ c ∧ (c : ℝ) ≤ n / k ^ (q + 1) + 2 := by
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hlow : (N : ℝ) / k - 1 ≤ ((N / k : ℕ) : ℝ) := by
    have := Nat.lt_mul_div_succ N (by omega : 0 < k)
    have h : (N : ℝ) < k * ((N / k : ℕ) + 1) := by exact_mod_cast this
    rw [div_sub_one hk0.ne', div_le_iff₀ hk0]
    nlinarith
  have hup : ((N / k : ℕ) : ℝ) ≤ (N : ℝ) / k := Nat.cast_div_le
  have hpow : (n : ℝ) / k ^ (q + 1) = (n : ℝ) / k ^ q / k := by rw [pow_succ, div_div]
  have e1 : ((n : ℝ) / k ^ q - 2) / k ≤ (N : ℝ) / k := div_le_div_of_nonneg_right h1 hk0.le
  have e2 : (N : ℝ) / k ≤ ((n : ℝ) / k ^ q + 2) / k := div_le_div_of_nonneg_right h2 hk0.le
  have e3 : (2 : ℝ) / k ≤ 1 := by rw [div_le_one hk0]; exact hkR
  rw [sub_div] at e1
  rw [add_div] at e2
  rw [hpow]
  rcases hc with rfl | rfl
  · constructor <;> linarith
  · push_cast
    constructor <;> linarith

/-- **Partition sequences.** -/
theorem exists_partSeq (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    {n k : ℕ} (hk : 2 ≤ k) (hn : ∀ j, #(cls part univ j) = n) (θ : ℕ → ℝ) :
    ∀ ℓ : ℕ, (∀ q < ℓ, 0 < θ q ∧ θ q ≤ 1) →
      (∀ q < ℓ, ∀ N : ℕ, (n : ℝ) / k ^ q - 2 ≤ N → (N : ℝ) ≤ n / k ^ q + 2 →
        2 * k ≤ N ∧ 2 * ((3 * N * 2 : ℕ) : ℝ) < (θ q ^ 2 * ((N / k : ℕ) : ℝ) / 32) ^ 2) →
      ∃ Pt : ℕ → ℕ → Finset W, Pt 0 0 = univ ∧
        (∀ q ≤ ℓ, ∀ i < k ^ q, ∃ N : ℕ, (∀ j, #(cls part (Pt q i) j) = N) ∧
          (n : ℝ) / k ^ q - 2 ≤ N ∧ (N : ℝ) ≤ n / k ^ q + 2) ∧
        ∀ q < ℓ, ∀ i < k ^ q,
          (∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i) ∧
          (∀ r < k, ∀ r' < k, r ≠ r' → Disjoint (Pt (q + 1) (k * i + r)) (Pt (q + 1) (k * i + r'))) ∧
          (∀ a ∈ Pt q i, ∃ r < k, a ∈ Pt (q + 1) (k * i + r)) ∧
          (∀ N, (∀ j, #(cls part (Pt q i) j) = N) →
            ∀ r < k, ∀ j, #(cls part (Pt (q + 1) (k * i + r)) j) = (eqSizes N k).getD r 0) ∧
          ∀ r < k, ∀ j, ∀ v ∈ Pt q i,
            |(#((cls part (Pt (q + 1) (k * i + r)) j).filter (G.Adj v)) : ℝ) -
              #((cls part (Pt q i) j).filter (G.Adj v)) * #(cls part (Pt (q + 1) (k * i + r)) j) /
                #(cls part (Pt q i) j)| ≤ θ q * #(cls part (Pt q i) j) := by
  classical
  have hk0 : 0 < k := by omega
  intro ℓ
  induction ℓ with
  | zero =>
    intro _ _
    refine ⟨fun _ _ => univ, rfl, fun q hq i hi => ?_, fun q hq => absurd hq (Nat.not_lt_zero _)⟩
    obtain rfl : q = 0 := Nat.le_zero.1 hq
    exact ⟨n, hn, by simp, by simp⟩
  | succ ℓ ih =>
    intro hθ hroom
    obtain ⟨Pt, h0, hsize, hsplit⟩ := ih (fun q hq => hθ q (by omega))
      (fun q hq => hroom q (by omega))
    -- split every part of level `ℓ`
    have hex : ∀ i, ∃ C : ℕ → Finset W, i < k ^ ℓ →
        (∀ r < k, C r ⊆ Pt ℓ i) ∧ (∀ r < k, ∀ r' < k, r ≠ r' → Disjoint (C r) (C r')) ∧
        (∀ a ∈ Pt ℓ i, ∃ r < k, a ∈ C r) ∧
        (∀ N, (∀ j, #(cls part (Pt ℓ i) j) = N) → ∀ r < k, ∀ j,
          #(cls part (C r) j) = (eqSizes N k).getD r 0) ∧
        ∀ r < k, ∀ j, ∀ v ∈ Pt ℓ i,
          |(#((cls part (C r) j).filter (G.Adj v)) : ℝ) -
            #((cls part (Pt ℓ i) j).filter (G.Adj v)) * #(cls part (C r) j) /
              #(cls part (Pt ℓ i) j)| ≤ θ ℓ * #(cls part (Pt ℓ i) j) := by
      intro i
      by_cases hi : i < k ^ ℓ
      · obtain ⟨N, hN, hN1, hN2⟩ := hsize ℓ le_rfl i hi
        obtain ⟨h2k, hr⟩ := hroom ℓ (by omega) N hN1 hN2
        obtain ⟨C, hsub, hdisj, hcov, hsz, hdeg⟩ := exists_kpartition G part (Pt ℓ i) hN hk0
          (by omega) (hθ ℓ (by omega)).1 (hθ ℓ (by omega)).2
          (by rw [card_eq_three_mul hN]; exact hr)
        refine ⟨C, fun _ => ⟨hsub, hdisj, hcov, fun N' hN' r hr' j => ?_, fun r hr' j v hv => ?_⟩⟩
        · have : N' = N := by rw [← hN' 0, hN 0]
          subst this
          exact hsz r hr' j
        · rw [hN j]
          exact hdeg r hr' j v hv
      · exact ⟨fun _ => ∅, fun h => absurd h hi⟩
    choose C hC using hex
    let Pt' : ℕ → ℕ → Finset W := fun q t => if q ≤ ℓ then Pt q t else C (t / k) (t % k)
    have hlow : ∀ q ≤ ℓ, Pt' q = Pt q := fun q hq => by
      funext t
      simp only [Pt', if_pos hq]
    have hnew : ∀ i r, r < k → Pt' (ℓ + 1) (k * i + r) = C i r := fun i r hr => by
      simp only [Pt', if_neg (by omega : ¬ ℓ + 1 ≤ ℓ)]
      have hm : (k * i + r) % k = r := by
        rw [Nat.add_comm, mul_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
      rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt hr, add_zero, hm]
    refine ⟨Pt', by rw [hlow 0 (Nat.zero_le _)]; exact h0, fun q hq i hi => ?_, fun q hq i hi => ?_⟩
    · rcases Nat.lt_or_ge q (ℓ + 1) with hq' | hq'
      · rw [hlow q (by omega)]
        exact hsize q (by omega) i hi
      · obtain rfl : q = ℓ + 1 := by omega
        -- the child `i = k (i / k) + i % k`
        have hik : i / k < k ^ ℓ := by
          rw [Nat.div_lt_iff_lt_mul hk0, ← pow_succ]
          exact hi
        have hrk : i % k < k := Nat.mod_lt _ hk0
        have hidx : Pt' (ℓ + 1) i = C (i / k) (i % k) := by
          simp only [Pt', if_neg (by omega : ¬ ℓ + 1 ≤ ℓ)]
        obtain ⟨N, hN, hN1, hN2⟩ := hsize ℓ le_rfl (i / k) hik
        refine ⟨(eqSizes N k).getD (i % k) 0, fun j => ?_, ?_⟩
        · rw [hidx]
          exact ((hC (i / k) hik).2.2.2.1 N hN (i % k) hrk j)
        · exact child_size_bounds hk hN1 hN2 (getD_eqSizes_mem hk0 hrk)
    · rcases Nat.lt_or_ge q ℓ with hq' | hq'
      · rw [hlow q (by omega), hlow (q + 1) (by omega)]
        exact hsplit q hq' i hi
      · obtain rfl : q = ℓ := by omega
        rw [hlow q le_rfl]
        obtain ⟨h1, h2, h3, h4, h5⟩ := hC i hi
        refine ⟨fun r hr => ?_, fun r hr r' hr' hne => ?_, fun a ha => ?_, fun N hN r hr j => ?_,
          fun r hr j v hv => ?_⟩
        · rw [hnew i r hr]; exact h1 r hr
        · rw [hnew i r hr, hnew i r' hr']; exact h2 r hr r' hr' hne
        · obtain ⟨r, hr, har⟩ := h3 a ha
          exact ⟨r, hr, by rw [hnew i r hr]; exact har⟩
        · rw [hnew i r hr]; exact h4 N hN r hr j
        · rw [hnew i r hr]; exact h5 r hr j v hv

end BKLOT
