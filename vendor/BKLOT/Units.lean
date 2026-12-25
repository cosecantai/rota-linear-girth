/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.EdgeExists

/-!
# Units: copies with absorbers for each of their options

Given `ℓ` edge-disjoint copies `J_s` in `G` and, for each, `M` options `O_s(t) ⊆ J_s` (with
`O_s(0) = J_s`), all `K₃`-divisible, Lemma 6.6 (`exists_absorbers_rho`, in `G` without the copies and
without the pairs inside a part) gives an absorber for every option. The unit `Q_s` is `J_s` with
its absorbers. The units are edge-disjoint, lie in `G`, have no edge inside a part outside the
copies, and `Q_s - Y` decomposes into triangles whenever `J_s - Y` is one of the options.
This is the construction of Proposition 10.7, used again for degree balancing.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

open Theta in
/-- **Units of copies and absorbers.** -/
theorem exists_units (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    (P : ℕ → Finset W) {k n ℓ M σ cm Δ Bv θ : ℕ} (w₀ : W)
    (hG3 : ∀ x y, G.Adj x y → part x ≠ part y)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hcover : ∀ j : Fin 3, cls part univ j = (range k).biUnion fun i => cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hσ : ∀ x (a : ℕ), a < k → ∀ j : Fin 3, part x ≠ j →
      #((cls part (P a) j).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hcm : ∀ a < k, ∀ j : Fin 3, #(cls part (P a) j) ≤ cm)
    (J : ℕ → Finset (Sym2 W)) (hJG : ∀ s < ℓ, J s ⊆ G.edgeFinset)
    (hJd : ∀ s < ℓ, ∀ s' < ℓ, s ≠ s' → Disjoint (J s) (J s'))
    (hJdeg : ∀ x, edeg ((range ℓ).biUnion J) x ≤ Δ)
    (O : ℕ → ℕ → Finset (Sym2 W)) (hMpos : 0 < M) (hO0 : ∀ s, O s 0 = J s)
    (hOJ : ∀ s < ℓ, ∀ t < M, O s t ⊆ J s)
    (hOv : ∀ s < ℓ, ∀ t < M, #(vset (O s t)) ≤ Bv)
    (hOdiv : ∀ s < ℓ, ∀ t < M, ∀ x (j j' : Fin 3), j ≠ part x → j' ≠ part x →
      dg (O s t) x (cls part univ j) = dg (O s t) x (cls part univ j'))
    (hθ : 0 < θ)
    (hroom : 4 * (θ + absBound Bv (Bv ^ 2) + M * Δ * absBound Bv (Bv ^ 2)) +
      2 * (ℓ * M) * absBound Bv (Bv ^ 2) ^ 2 / θ + absBound Bv (Bv ^ 2) <
      n - 4 * (k * σ + cm + Δ) - 4 - Bv) :
    ∃ Q : ℕ → Finset (Sym2 W),
      (∀ s < ℓ, J s ⊆ Q s) ∧ (∀ s < ℓ, Q s ⊆ G.edgeFinset) ∧
      (∀ s < ℓ, ∀ s' < ℓ, s ≠ s' → Disjoint (Q s) (Q s')) ∧
      (∀ s < ℓ, ∀ t < M, ∀ Y ⊆ J s, J s \ Y = O s t → HasTriDecomp (Q s \ Y)) ∧
      (∀ s < ℓ, ∀ x y, s(x, y) ∈ Q s → s(x, y) ∉ J s → ¬ ∃ a < k, x ∈ P a ∧ y ∈ P a) ∧
      ∀ x, edeg ((range ℓ).biUnion Q) x ≤
        Δ + (θ + absBound Bv (Bv ^ 2) + M * Δ * absBound Bv (Bv ^ 2)) := by
  classical
  set U := (range ℓ).biUnion J with hU
  have hJU : ∀ s < ℓ, J s ⊆ U := fun s hs => subset_biUnion_of_mem J (mem_range.2 hs)
  set Hab : ℕ → Finset (Sym2 W) := fun i => O (i / M) (i % M) with hHab
  have hdiv_lt : ∀ i < ℓ * M, i / M < ℓ := fun i hi =>
    Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
  have hHabJ : ∀ i < ℓ * M, Hab i ⊆ J (i / M) := fun i hi =>
    hOJ _ (hdiv_lt i hi) _ (Nat.mod_lt _ hMpos)
  have hHabG : ∀ i < ℓ * M, Hab i ⊆ G.edgeFinset := fun i hi =>
    (hHabJ i hi).trans (hJG _ (hdiv_lt i hi))
  -- the host graph of the absorbers
  set G' := delEdges (sepG G P k) U with hG'
  have hnon : ∀ x (i : Fin 3), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G'.Adj x w) ≤ k * σ + cm + Δ := by
    intro x i hi
    set A1 := (range k).biUnion fun (a : ℕ) => (cls part (P a) i).filter fun w => ¬ G.Adj x w
    set A2 := ((range k).filter fun (a : ℕ) => x ∈ P a).biUnion fun (a : ℕ) => cls part (P a) i
    set A3 := univ.filter fun w => s(x, w) ∈ U
    have hsub : (univ.filter fun w => part w = i ∧ ¬ G'.Adj x w) ⊆ A1 ∪ A2 ∪ A3 := by
      intro w hw
      obtain ⟨-, hwi, hw⟩ := mem_filter.1 hw
      have hwcls : w ∈ cls part univ i := by simp [cls, hwi]
      rw [hcover i] at hwcls
      obtain ⟨a, ha, hwa⟩ := mem_biUnion.1 hwcls
      have ha' := mem_range.1 ha
      by_cases hG : G.Adj x w
      · by_cases hsame : ∃ i' < k, x ∈ P i' ∧ w ∈ P i'
        · obtain ⟨i', hi', hx', hw'⟩ := hsame
          have : i' = a := by
            by_contra hne
            exact disjoint_left.1 (hdisjP i' hi' a ha' hne) hw' (cls_subset _ _ _ hwa)
          subst this
          exact mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨i',
            mem_filter.2 ⟨mem_range.2 hi', hx'⟩, hwa⟩))
        · have hU' : s(x, w) ∈ U := by
            by_contra hn
            exact hw ⟨⟨hG, hsame⟩, hn⟩
          exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hU'⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨a, ha,
          mem_filter.2 ⟨hwa, hG⟩⟩))
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_))
    · refine card_biUnion_le.trans ?_
      calc ∑ a ∈ range k, #((cls part (P a) i).filter fun w => ¬ G.Adj x w)
          ≤ ∑ _a ∈ range k, σ := sum_le_sum fun a ha => hσ x a (mem_range.1 ha) i (Ne.symm hi)
        _ = k * σ := by simp
    · refine card_biUnion_le.trans ?_
      have hle1 : #((range k).filter fun (a : ℕ) => x ∈ P a) ≤ 1 := by
        refine card_le_one.2 fun a ha b hb => ?_
        by_contra hne
        exact disjoint_left.1 (hdisjP a (mem_range.1 (mem_filter.1 ha).1) b
          (mem_range.1 (mem_filter.1 hb).1) hne) (mem_filter.1 ha).2 (mem_filter.1 hb).2
      calc ∑ a ∈ (range k).filter (fun (a : ℕ) => x ∈ P a), #(cls part (P a) i)
          ≤ ∑ _a ∈ (range k).filter (fun (a : ℕ) => x ∈ P a), cm :=
            sum_le_sum fun a ha => hcm a (mem_range.1 (mem_filter.1 ha).1) i
        _ = #((range k).filter fun (a : ℕ) => x ∈ P a) * cm := by rw [sum_const, smul_eq_mul]
        _ ≤ 1 * cm := Nat.mul_le_mul_right _ hle1
        _ = cm := Nat.one_mul _
    · exact (card_nbrs_le_edeg U x).trans (hJdeg x)
  -- the number of graphs to absorb through a vertex
  have hρ : ∀ x, #((range (ℓ * M)).filter fun i => x ∈ vset (Hab i)) ≤ M * Δ := by
    intro x
    have hcopies : #((range ℓ).filter fun s => x ∈ vset (J s)) ≤ Δ := by
      refine le_trans ?_ (hJdeg x)
      have hex : ∀ s, ∃ e : Sym2 W, s ∈ (range ℓ).filter (fun s => x ∈ vset (J s)) →
          e ∈ J s ∧ x ∈ e := by
        intro s
        by_cases hs : s ∈ (range ℓ).filter (fun s => x ∈ vset (J s))
        · obtain ⟨e, he, hxe⟩ := mem_vset.1 (mem_filter.1 hs).2
          exact ⟨e, fun _ => ⟨he, hxe⟩⟩
        · exact ⟨s(x, x), fun h => absurd h hs⟩
      choose e he using hex
      refine card_le_card_of_injOn e (fun s hs => ?_) (fun s hs s' hs' h => ?_)
      · have hs1 := mem_coe.1 hs
        obtain ⟨h1, h2⟩ := he s hs1
        exact mem_filter.2 ⟨mem_biUnion.2 ⟨s, (mem_filter.1 hs1).1, h1⟩, h2⟩
      · have hs1 := mem_coe.1 hs
        have hs1' := mem_coe.1 hs'
        by_contra hne
        have h2 : e s ∈ J s' := by rw [h]; exact (he s' hs1').1
        exact disjoint_left.1 (hJd s (mem_range.1 (mem_filter.1 hs1).1) s'
          (mem_range.1 (mem_filter.1 hs1').1) hne) (he s hs1).1 h2
    refine (card_le_mul_card_image (f := fun i => i / M) _ M fun s hs => ?_).trans
      (Nat.mul_le_mul_left _ ((card_le_card fun s hs => ?_).trans hcopies))
    · refine (card_le_card_of_injOn (fun i => i % M) (fun i hi => mem_range.2
        (Nat.mod_lt _ hMpos)) fun i hi i' hi' h => ?_).trans (card_range M).le
      obtain ⟨-, hi⟩ := mem_filter.1 hi
      obtain ⟨-, hi'⟩ := mem_filter.1 hi'
      rw [← Nat.div_add_mod i M, ← Nat.div_add_mod i' M, hi, hi']
      simp only at h
      rw [h]
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
      obtain ⟨hi, hx⟩ := mem_filter.1 hi
      have hi := mem_range.1 hi
      exact mem_filter.2 ⟨mem_range.2 (hdiv_lt i hi),
        biUnion_subset_biUnion_of_subset_left _ (hHabJ i hi) hx⟩
  -- the absorbers
  obtain ⟨A, hAG, -, hAd, hAHd, hAdd, hAdeg⟩ := exists_absorbers_rho G' part (n := n)
    (s := k * σ + cm + Δ) (m := ℓ * M) (k := Bv) (θ := θ) (ρ := M * Δ) w₀ hpart hnon Hab
    (fun i hi e he => SimpleGraph.not_isDiag_of_mem_edgeFinset (hHabG i hi he))
    (fun i hi x y h => hG3 x y (SimpleGraph.mem_edgeFinset.1 (hHabG i hi h)))
    (fun i hi x _ => by
      rw [card_vset_filter_eq_dg, card_vset_filter_eq_dg]
      exact hOdiv _ (hdiv_lt i hi) _ (Nat.mod_lt _ hMpos) x _ _
        (by generalize part x = t; revert t; decide)
        (by generalize part x = t; revert t; decide))
    (fun i hi => hOv _ (hdiv_lt i hi) _ (Nat.mod_lt _ hMpos)) hθ hρ hroom
  -- indices
  have hdm : ∀ s t, t < M → (s * M + t) / M = s ∧ (s * M + t) % M = t := by
    intro s t ht
    rw [Nat.add_comm (s * M) t]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt ht, Nat.zero_add]
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  have hidx : ∀ s < ℓ, ∀ t < M, s * M + t < ℓ * M := by
    intro s hs t ht
    calc s * M + t < s * M + M := by omega
      _ = (s + 1) * M := (Nat.succ_mul s M).symm
      _ ≤ ℓ * M := Nat.mul_le_mul_right _ hs
  have hHabst : ∀ s t, t < M → Hab (s * M + t) = O s t := by
    intro s t ht
    simp only [hHab, (hdm s t ht).1, (hdm s t ht).2]
  have hAU : ∀ i < ℓ * M, Disjoint (A i) U := fun i hi =>
    disjoint_left.2 fun e he heU => (mem_edgeFinset_delEdges (hAG i hi he)).2 heU
  have hAsep : ∀ i < ℓ * M, ∀ x y, s(x, y) ∈ A i → ¬ ∃ a < k, x ∈ P a ∧ y ∈ P a := by
    intro i hi x y h
    have := (mem_edgeFinset_delEdges (hAG i hi h)).1
    exact (SimpleGraph.mem_edgeFinset.1 this).2
  set AA : ℕ → Finset (Sym2 W) := fun s => (range M).biUnion fun t => A (s * M + t) with hAA
  have hAAd : ∀ s < ℓ, ∀ s' < ℓ, ∀ t < M, ∀ t' < M, (s, t) ≠ (s', t') →
      Disjoint (A (s * M + t)) (A (s' * M + t')) := by
    intro s hs s' hs' t ht t' ht' hne
    refine hAdd _ (hidx s hs t ht) _ (hidx s' hs' t' ht') fun h => hne ?_
    obtain ⟨h1, h2⟩ := idx_inj ht ht' h
    rw [h1, h2]
  have hJAA : ∀ s < ℓ, ∀ s' < ℓ, Disjoint (J s) (AA s') := by
    intro s hs s' hs'
    rw [disjoint_biUnion_right]
    intro t ht
    exact ((hAU _ (hidx s' hs' t (mem_range.1 ht))).mono_right (hJU s hs)).symm
  refine ⟨fun s => J s ∪ AA s, fun s _ => subset_union_left, fun s hs => ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.1 he with he | he
    · exact hJG s hs he
    · obtain ⟨t, ht, he⟩ := mem_biUnion.1 he
      have := (mem_edgeFinset_delEdges (hAG _ (hidx s hs t (mem_range.1 ht)) he)).1
      induction e using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.2 (SimpleGraph.mem_edgeFinset.1 this).1
  · intro s hs s' hs' hne
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hJd s hs s' hs' hne, hJAA s hs s' hs'⟩,
      disjoint_union_right.2 ⟨(hJAA s' hs' s hs).symm, ?_⟩⟩
    rw [disjoint_biUnion_left]
    intro t ht
    rw [disjoint_biUnion_right]
    intro t' ht'
    exact hAAd s hs s' hs' t (mem_range.1 ht) t' (mem_range.1 ht') fun h => hne (congrArg Prod.fst h)
  · intro s hs t ht Y hY hJY
    have hset : (J s ∪ AA s) \ Y = O s t ∪ AA s := by
      rw [← hJY]
      ext e
      simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨h | h, hY'⟩
        · exact Or.inl ⟨h, hY'⟩
        · exact Or.inr h
      · rintro (⟨h, hY'⟩ | h)
        · exact ⟨Or.inl h, hY'⟩
        · exact ⟨Or.inr h, fun hY' => disjoint_left.1 (hJAA s hs s hs) (hY hY') h⟩
    rw [hset]
    refine hasTriDecomp_unit ht (fun t ht => hAd _ (hidx s hs t ht))
      (fun t ht t' ht' hne => hAAd s hs s hs t ht t' ht' fun h => hne (congrArg Prod.snd h))
      (fun t' ht' => ((hAU _ (hidx s hs t' ht')).mono_right
        ((hOJ s hs t ht).trans (hJU s hs))).symm) ?_
    have := hAHd _ (hidx s hs t ht)
    rwa [hHabst s t ht] at this
  · intro s hs x y h hJ
    rcases mem_union.1 h with h | h
    · exact absurd h hJ
    · obtain ⟨t, ht, h⟩ := mem_biUnion.1 h
      exact hAsep _ (hidx s hs t (mem_range.1 ht)) x y h
  · intro x
    have hsub : (range ℓ).biUnion (fun s => J s ∪ AA s) ⊆ U ∪ (range (ℓ * M)).biUnion A := by
      intro e he
      obtain ⟨s, hs, he⟩ := mem_biUnion.1 he
      rcases mem_union.1 he with he | he
      · exact mem_union_left _ (hJU s (mem_range.1 hs) he)
      · obtain ⟨t, ht, he⟩ := mem_biUnion.1 he
        exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_range.2
          (hidx s (mem_range.1 hs) t (mem_range.1 ht)), he⟩)
    exact (edeg_mono hsub x).trans ((edeg_union_le _ _ x).trans
      (Nat.add_le_add (hJdeg x) (hAdeg x)))

end BKLOT
