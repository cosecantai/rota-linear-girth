/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.AbsorbersRho
public import BKLOT.Lemma111Aux
public import BKLOT.Lemma74

/-!
# Absorbers for the final parts

Given pairwise disjoint sets `U t` (`t < T`) of at most `B₀` vertices, we set aside, in a host
graph `G'` of high minimum degree, edge-disjoint absorbers (Lemma 6.6 with bounded multiplicity,
`BKLOT.exists_absorbers_rho`) for all balanced subsets of the edges of `E` inside the `U t`.
Every balanced set `L` of edges of `E` inside the `U t`, disjoint from the absorbers, is then
absorbed: the absorbers together with `L` have a triangle decomposition.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The balanced sets of edges inside `U`. -/
def balSets (part : W → Fin 3) (E : Finset (Sym2 W)) (U : Finset W) : Finset (Finset (Sym2 W)) :=
  (insideE U E).powerset.filter fun X => ∀ x ∈ vset X,
    #((vset X).filter fun y => s(x, y) ∈ X ∧ part y = part x + 1) =
      #((vset X).filter fun y => s(x, y) ∈ X ∧ part y = part x + 2)

theorem card_insideE_le (E : Finset (Sym2 W)) (U : Finset W) : #(insideE U E) ≤ #U ^ 2 := by
  have hsub : insideE U E ⊆ U.sym2 := by
    intro e he
    rw [mem_sym2_iff]
    exact (mem_filter.1 he).2
  refine (card_le_card hsub).trans ?_
  rw [card_sym2]
  have h : Nat.choose (#U + 1) 2 ≤ #U ^ 2 ∨ #U = 0 := by
    rcases Nat.eq_zero_or_pos #U with h | h
    · exact Or.inr h
    · left
      rw [Nat.choose_two_right]
      have : (#U + 1) * (#U + 1 - 1) ≤ 2 * #U ^ 2 := by
        rw [Nat.add_sub_cancel]; nlinarith
      exact (Nat.div_le_iff_le_mul_add_pred (by norm_num)).2 (by nlinarith)
  rcases h with h | h
  · exact h
  · rw [h]; decide

theorem card_balSets_le (part : W → Fin 3) (E : Finset (Sym2 W)) (U : Finset W) {B₀ : ℕ}
    (hU : #U ≤ B₀) : #(balSets part E U) ≤ 2 ^ (B₀ ^ 2) := by
  refine (card_filter_le _ _).trans ?_
  rw [card_powerset]
  exact Nat.pow_le_pow_right (by norm_num) ((card_insideE_le E U).trans
    (Nat.pow_le_pow_left hU 2))

/-- **Absorbers for the final parts.** -/
theorem exists_final_absorbers (G' : SimpleGraph W) [DecidableRel G'.Adj] (part : W → Fin 3)
    {n s B₀ T θ : ℕ} (w₀ : W)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hnon : ∀ x (i : Fin 3), i ≠ part x → #(univ.filter fun w => part w = i ∧ ¬ G'.Adj x w) ≤ s)
    (U : ℕ → Finset W) (hUdisj : ∀ t < T, ∀ t' < T, t ≠ t' → Disjoint (U t) (U t'))
    (hUsz : ∀ t < T, #(U t) ≤ B₀) (E : Finset (Sym2 W))
    (hE3 : ∀ x y, s(x, y) ∈ E → part x ≠ part y) (hθ : 0 < θ)
    (hroom : 4 * (θ + absBound B₀ (B₀ ^ 2) + 2 ^ (B₀ ^ 2) * absBound B₀ (B₀ ^ 2)) +
      2 * (T * 2 ^ (B₀ ^ 2)) * absBound B₀ (B₀ ^ 2) ^ 2 / θ + absBound B₀ (B₀ ^ 2) <
      n - 4 * s - 4 - B₀) :
    ∃ A ⊆ G'.edgeFinset, HasTriDecomp A ∧
      (∀ x, edeg A x ≤ θ + absBound B₀ (B₀ ^ 2) + 2 ^ (B₀ ^ 2) * absBound B₀ (B₀ ^ 2)) ∧
      ∀ L ⊆ E, (∀ e ∈ L, ∃ t < T, ∀ v ∈ e, v ∈ U t) →
        (∀ v j j', j ≠ part v → j' ≠ part v →
          dg L v (cls part univ j) = dg L v (cls part univ j')) →
        Disjoint A L → HasTriDecomp (A ∪ L) := by
  classical
  -- the family of all balanced sets
  set Fam := (range T).sigma fun t => balSets part E (U t) with hFam
  set m := #Fam with hm
  set eq := Fam.equivFin with heq
  set H : ℕ → Finset (Sym2 W) := fun i => if h : i < m then (eq.symm ⟨i, h⟩).1.2 else ∅ with hH
  have hHmem : ∀ i (hi : i < m), (eq.symm ⟨i, hi⟩).1 ∈ Fam := fun i hi => (eq.symm ⟨i, hi⟩).2
  have hHspec : ∀ i < m, ∃ t < T, H i ∈ balSets part E (U t) := by
    intro i hi
    have := mem_sigma.1 (hHmem i hi)
    refine ⟨(eq.symm ⟨i, hi⟩).1.1, mem_range.1 this.1, ?_⟩
    simp only [hH, dif_pos hi]
    exact this.2
  have hHin : ∀ i < m, ∃ t < T, ∀ e ∈ H i, ∀ v ∈ e, v ∈ U t := by
    intro i hi
    obtain ⟨t, ht, hb⟩ := hHspec i hi
    exact ⟨t, ht, fun e he => (mem_filter.1 (mem_powerset.1 (mem_filter.1 hb).1 he)).2⟩
  have hHE : ∀ i < m, H i ⊆ E := by
    intro i hi
    obtain ⟨t, ht, hb⟩ := hHspec i hi
    exact fun e he => (mem_filter.1 (mem_powerset.1 (mem_filter.1 hb).1 he)).1
  -- the absorbers
  obtain ⟨A, hAG, hAH, hAdec, hAHdec, hAdisj, hAdeg⟩ := exists_absorbers_rho G' part
    (s := s) (m := m) (k := B₀) (θ := θ) (ρ := 2 ^ (B₀ ^ 2)) w₀ hpart hnon H
    (fun i hi e he hd => by
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mk_isDiag_iff] at hd
        subst hd
        exact hE3 a a (hHE i hi he) rfl)
    (fun i hi x y h => hE3 x y (hHE i hi h))
    (fun i hi => by
      obtain ⟨t, ht, hb⟩ := hHspec i hi
      exact (mem_filter.1 hb).2)
    (fun i hi => by
      obtain ⟨t, ht, hall⟩ := hHin i hi
      refine (card_le_card fun x hx => ?_).trans (hUsz t ht)
      obtain ⟨e, he, hxe⟩ := mem_vset.1 hx
      exact hall e he x hxe)
    hθ
    (by
      intro x
      -- the indices whose set contains `x` come from the part of `x`
      by_cases hx : ∃ t < T, x ∈ U t
      · obtain ⟨t, ht, hxt⟩ := hx
        refine le_trans ?_ (card_balSets_le part E (U t) (hUsz t ht))
        refine card_le_card_of_injOn (fun i => H i) (fun i hi' => ?_) (fun i hi' i' hi'' hii => ?_)
        · obtain ⟨hi, hxv⟩ := mem_filter.1 hi'
          have hi := mem_range.1 hi
          obtain ⟨t', ht', hb⟩ := hHspec i hi
          obtain ⟨e, he, hxe⟩ := mem_vset.1 hxv
          have hxt' : x ∈ U t' := (mem_filter.1 (mem_powerset.1 (mem_filter.1 hb).1 he)).2 x hxe
          have : t' = t := by
            by_contra hne
            exact disjoint_left.1 (hUdisj t' ht' t ht hne) hxt' hxt
          subst this
          exact hb
        · have hi := mem_range.1 (mem_filter.1 (mem_coe.1 hi')).1
          have hi'' := mem_range.1 (mem_filter.1 (mem_coe.1 ‹i' ∈ _›)).1
          have hfst : ∀ j (hj : j < m), x ∈ vset (H j) → (eq.symm ⟨j, hj⟩).1.1 = t := by
            intro j hj hxj
            have hmem := mem_sigma.1 (hHmem j hj)
            obtain ⟨e, he, hxe⟩ := mem_vset.1 hxj
            simp only [hH, dif_pos hj] at he
            have hxU := (mem_filter.1 (mem_powerset.1 (mem_filter.1 hmem.2).1 he)).2 x hxe
            by_contra hne
            exact disjoint_left.1 (hUdisj _ (mem_range.1 hmem.1) t ht hne) hxU hxt
          have h1 := hfst i hi (mem_filter.1 (mem_coe.1 hi')).2
          have h2 := hfst i' hi'' (mem_filter.1 (mem_coe.1 ‹i' ∈ _›)).2
          simp only [hH, dif_pos hi, dif_pos hi''] at hii
          have hp : (eq.symm ⟨i, hi⟩).1 = (eq.symm ⟨i', hi''⟩).1 :=
            Sigma.ext (h1.trans h2.symm) (heq_of_eq hii)
          have := eq.symm.injective (Subtype.ext hp)
          exact congrArg Fin.val this
      · push Not at hx
        rw [card_eq_zero.2]
        · exact Nat.zero_le _
        rw [filter_eq_empty_iff]
        intro i hi hxv
        obtain ⟨t, ht, hall⟩ := hHin i (mem_range.1 hi)
        obtain ⟨e, he, hxe⟩ := mem_vset.1 hxv
        exact hx t ht (hall e he x hxe))
    (by
      refine lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_left (Nat.div_le_div_right
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ ?_))) _) _) hroom
      -- `m ≤ T 2^{B₀²}`
      rw [hm, hFam, card_sigma]
      calc ∑ t ∈ range T, #(balSets part E (U t)) ≤ ∑ _t ∈ range T, 2 ^ (B₀ ^ 2) :=
            sum_le_sum fun t ht => card_balSets_le part E (U t) (hUsz t (mem_range.1 ht))
        _ = T * 2 ^ (B₀ ^ 2) := by rw [sum_const, card_range, smul_eq_mul])
  set Aall := (range m).biUnion A with hAall
  have hAdisj' : ((range m : Finset ℕ) : Set ℕ).PairwiseDisjoint A := fun i hi i' hi' h =>
    hAdisj i (mem_range.1 hi) i' (mem_range.1 hi') h
  refine ⟨Aall, biUnion_subset.2 fun i hi => hAG i (mem_range.1 hi),
    HasTriDecomp.biUnion (fun i hi => hAdec i (mem_range.1 hi)) hAdisj', hAdeg, ?_⟩
  intro L hLE hLin hLbal hAL
  -- the piece of `L` used at index `i`
  set M : ℕ → Finset (Sym2 W) := fun i => if h : i < m then
    (if ∃ t < T, (eq.symm ⟨i, h⟩).1 = Sigma.mk t (insideE (U t) L) ∧ (insideE (U t) L).Nonempty
      then H i else ∅) else ∅ with hM
  have hMspec : ∀ i (hi : i < m), M i = ∅ ∨ ∃ t < T,
      (eq.symm ⟨i, hi⟩).1 = Sigma.mk t (insideE (U t) L) ∧
      M i = insideE (U t) L ∧ (insideE (U t) L).Nonempty := by
    intro i hi
    by_cases hc : ∃ t < T, (eq.symm ⟨i, hi⟩).1 = Sigma.mk t (insideE (U t) L) ∧ (insideE (U t) L).Nonempty
    · have hc' := hc
      obtain ⟨t, ht, hp, hne⟩ := hc
      refine Or.inr ⟨t, ht, hp, ?_, hne⟩
      simp only [hM, dif_pos hi, if_pos hc', hH]
      rw [hp]
    · left
      simp only [hM, dif_pos hi, if_neg hc]
  -- a balanced piece
  have hbal : ∀ t < T, insideE (U t) L ∈ balSets part E (U t) := by
    intro t ht
    refine mem_filter.2 ⟨mem_powerset.2 fun e he => mem_filter.2 ⟨hLE (mem_filter.1 he).1,
      (mem_filter.1 he).2⟩, fun x hx => ?_⟩
    obtain ⟨e₀, he₀, hxe₀⟩ := mem_vset.1 hx
    have hxU : x ∈ U t := (mem_filter.1 he₀).2 x hxe₀
    have hcount : ∀ c : Fin 3, ((vset (insideE (U t) L)).filter fun y =>
        s(x, y) ∈ insideE (U t) L ∧ part y = c) = nbIn L x (cls part univ c) := by
      intro c
      ext y
      simp only [mem_filter, mem_nbIn, cls, mem_univ, true_and, mem_vset]
      constructor
      · rintro ⟨-, he, hy⟩; exact ⟨hy, (mem_filter.1 he).1⟩
      · rintro ⟨hy, he⟩
        obtain ⟨t', ht', hall⟩ := hLin _ he
        have : t' = t := by
          by_contra hne
          exact disjoint_left.1 (hUdisj t' ht' t ht hne) (hall x (Sym2.mem_mk_left _ _)) hxU
        subst this
        have heI : s(x, y) ∈ insideE (U t') L := mem_filter.2 ⟨he, hall⟩
        exact ⟨⟨_, heI, Sym2.mem_mk_right _ _⟩, heI, hy⟩
    rw [hcount, hcount]
    have hne1 : part x + 1 ≠ part x := by generalize part x = a; revert a; decide
    have hne2 : part x + 2 ≠ part x := by generalize part x = a; revert a; decide
    exact hLbal x _ _ hne1 hne2
  have hset : Aall ∪ L = (range m).biUnion fun i => A i ∪ M i := by
    ext e
    simp only [mem_union, mem_biUnion, mem_range, hAall]
    constructor
    · rintro (⟨i, hi, he⟩ | he)
      · exact ⟨i, hi, Or.inl he⟩
      · obtain ⟨t, ht, hall⟩ := hLin e he
        have hX : insideE (U t) L ∈ balSets part E (U t) := hbal t ht
        have hpF : (Sigma.mk t (insideE (U t) L) : Σ _ : ℕ, Finset (Sym2 W)) ∈ Fam :=
          mem_sigma.2 ⟨mem_range.2 ht, hX⟩
        set i := (eq ⟨_, hpF⟩ : Fin m) with hi
        have hpi : (eq.symm ⟨i.1, i.2⟩).1 = Sigma.mk t (insideE (U t) L) := by
          have : (⟨i.1, i.2⟩ : Fin m) = i := rfl
          rw [this, hi, Equiv.symm_apply_apply]
        have hne : (insideE (U t) L).Nonempty := ⟨e, mem_filter.2 ⟨he, hall⟩⟩
        have hc' : ∃ t' < T, (eq.symm ⟨i.1, i.2⟩).1 = Sigma.mk t' (insideE (U t') L) ∧
            (insideE (U t') L).Nonempty := ⟨t, ht, hpi, hne⟩
        refine ⟨i.1, i.2, Or.inr ?_⟩
        have hMi : M i.1 = insideE (U t) L := by
          simp only [hM, hH]
          rw [dif_pos i.2, if_pos hc', dif_pos i.2, hpi]
        rw [hMi]
        exact mem_filter.2 ⟨he, hall⟩
    · rintro ⟨i, hi, he | he⟩
      · exact Or.inl ⟨i, hi, he⟩
      · rcases hMspec i hi with h0 | ⟨t, ht, -, hMt, -⟩
        · rw [h0] at he; simp at he
        · rw [hMt] at he; exact Or.inr (mem_filter.1 he).1
  rw [hset]
  refine HasTriDecomp.biUnion (fun i hi => ?_) (fun i hi i' hi' hii => ?_)
  · have hi := mem_range.1 hi
    rcases hMspec i hi with h0 | ⟨t, ht, hp, hMt, hne⟩
    · rw [h0, union_empty]; exact hAdec i hi
    · have hc' : ∃ t' < T, (eq.symm ⟨i, hi⟩).1 = Sigma.mk t' (insideE (U t') L) ∧
          (insideE (U t') L).Nonempty := ⟨t, ht, hp, hne⟩
      have : M i = H i := by
        simp only [hM, dif_pos hi, if_pos hc']
      rw [this]; exact hAHdec i hi
  · have hi := mem_range.1 hi
    have hi' := mem_range.1 hi'
    simp only [Function.onFun]
    have hMA : ∀ j < m, M j ⊆ L := by
      intro j hj
      rcases hMspec j hj with h0 | ⟨t, ht, -, hMt, -⟩
      · rw [h0]; exact empty_subset _
      · rw [hMt]; exact filter_subset _ _
    have hAA : ∀ j < m, A j ⊆ Aall := fun j hj => subset_biUnion_of_mem _ (mem_range.2 hj)
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hAdisj i hi i' hi' hii,
      disjoint_of_subset_left (hAA i hi) (disjoint_of_subset_right (hMA i' hi') hAL)⟩,
      disjoint_union_right.2 ⟨disjoint_of_subset_right (hAA i' hi') (disjoint_of_subset_left
        (hMA i hi) hAL.symm), ?_⟩⟩
    rcases hMspec i hi with h0 | ⟨t, ht, hp, hMt, hne⟩
    · rw [h0]; exact disjoint_empty_left _
    rcases hMspec i' hi' with h0' | ⟨t', ht', hp', hMt', hne'⟩
    · rw [h0']; exact disjoint_empty_right _
    rw [hMt, hMt']
    by_cases htt : t = t'
    · subst htt
      exfalso
      have := eq.symm.injective (Subtype.ext (hp.trans hp'.symm))
      exact hii (congrArg Fin.val this)
    · refine disjoint_left.2 fun e h1 h2 => ?_
      induction e using Sym2.ind with
      | _ a b =>
        exact disjoint_left.1 (hUdisj t ht t' ht' htt) ((mem_filter.1 h1).2 a (Sym2.mem_mk_left _ _))
          ((mem_filter.1 h2).2 a (Sym2.mem_mk_left _ _))

end BKLOT
