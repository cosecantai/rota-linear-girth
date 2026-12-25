/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Routing

/-!
# The routing lemma (the core of Lemma 10.9 of BKLOT)
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem card_filter_pair {α : Type*} [DecidableEq α] {p p' : α} (h : p ≠ p') (P : α → Prop)
    [DecidablePred P] :
    #(({p, p'} : Finset α).filter P) = (if P p then 1 else 0) + (if P p' then 1 else 0) := by
  rw [filter_insert, filter_singleton]
  split_ifs with h1 h2 h2
  · rw [card_insert_of_notMem (by simp [h]), card_singleton]
  · simp
  · simp
  · simp

/-- **Lemma 10.9, the routing.** Surplus and deficit with equal totals on a cell `C` are joined by
edge-disjoint paths of length two in the rook graph; the directed edges `E` of the paths satisfy
`out(v) + dfc v = in(v) + sur v`. -/
theorem exists_routing (C : Finset W) {q : ℕ} (hq : 0 < q) (sur dfc : W → ℕ) (w₀ : W)
    (hsC : ∀ v, 0 < sur v → v ∈ C) (hdC : ∀ v, 0 < dfc v → v ∈ C)
    (hdisj : ∀ v, sur v = 0 ∨ dfc v = 0) (hsum : ∑ v ∈ C, sur v = ∑ v ∈ C, dfc v)
    {F θ : ℕ} (hθ : 0 < θ) (hF : ∀ v, sur v + dfc v ≤ F)
    (hroom : 2 * (θ + 3 + F * 3) + 2 * (∑ v ∈ C, sur v) * 3 ^ 2 / θ + 3 < #C / q ^ 2 - 2) :
    ∃ E : Finset (W × W), (∀ e ∈ E, e.1 ∈ C ∧ e.2 ∈ C ∧ e.1 ≠ e.2 ∧
        (rRow C q e.1 = rRow C q e.2 ∨ rCol C q e.1 = rCol C q e.2)) ∧
      ∀ v, #(E.filter fun e => e.1 = v) + dfc v = #(E.filter fun e => e.2 = v) + sur v := by
  classical
  set US := units C sur with hUS
  set UD := units C dfc with hUD
  set L := #US with hL
  have hLD : #UD = L := by rw [hUD, hL, hUS, card_units, card_units, hsum]
  set xs : ℕ → W := unitAt US w₀ with hxsd
  set ys : ℕ → W := unitAt UD w₀ with hysd
  have hxs : ∀ i < L, xs i ∈ C ∧ 0 < sur (xs i) := fun i hi => by
    obtain ⟨p, hp, h⟩ := unitAt_mem (w₀ := w₀) hi
    rw [hxsd, h]
    exact pos_of_mem_units hp
  have hys : ∀ i < L, ys i ∈ C ∧ 0 < dfc (ys i) := fun i hi => by
    obtain ⟨p, hp, h⟩ := unitAt_mem (U := UD) (w₀ := w₀) (by rw [hLD]; exact hi)
    rw [hysd, h]
    exact pos_of_mem_units hp
  have hxy : ∀ i < L, xs i ≠ ys i := fun i hi h => by
    have h1 := (hxs i hi).2
    have h2 := (hys i hi).2
    rw [h] at h1
    rcases hdisj (ys i) with h3 | h3 <;> omega
  have hcx : ∀ v, #((range L).filter fun i => xs i = v) = sur v := fun v => by
    rw [hL, hxsd, card_unitAt, hUS, card_units_fibre hsC]
  have hcy : ∀ v, #((range L).filter fun i => ys i = v) = dfc v := fun v => by
    rw [← hLD, hysd, card_unitAt, hUD, card_units_fibre hdC]
  -- the paths
  let g : ℕ → Gadget W := fun i => ⟨pathA, 2, fun u => if u = 0 then xs i else ys i, fun _ => C⟩
  have hroot : ∀ x, rootCount g L x ≤ F := by
    intro x
    refine le_trans ?_ (hF x)
    rw [← hcx x, ← hcy x]
    refine (card_le_card fun i hi => ?_).trans (card_union_le _ _)
    obtain ⟨hi, hx⟩ := mem_filter.1 hi
    obtain ⟨u, -, hux⟩ := mem_image.1 hx
    change (if u = 0 then xs i else ys i) = x at hux
    rw [mem_union, mem_filter, mem_filter]
    by_cases hu0 : u = 0
    · rw [if_pos hu0] at hux
      exact Or.inl ⟨hi, hux⟩
    · rw [if_neg hu0] at hux
      exact Or.inr ⟨hi, hux⟩
  have hB : #(supp pathA) ≤ 3 := (card_le_card supp_pathA).trans (by decide)
  obtain ⟨f, hemb, hdisjE, -⟩ := exists_many_embeddings (rookG C q) (d := 2) (B := 3) (ρ := F)
    (m := L) hθ g (fun _ _ => natDegen_pathA) (fun _ _ => loopless_pathA)
    (fun _ _ => touches_pathA) (fun i hi u hu v hv hu2 hv2 h => by
      change (if u = 0 then xs i else ys i) = (if v = 0 then xs i else ys i) at h
      interval_cases u <;> interval_cases v
      · rfl
      · simp at h; exact absurd h (hxy i hi)
      · simp at h; exact absurd h.symm (hxy i hi)
      · rfl)
    (fun _ _ => hB) hroot (by
      intro i hi v hv hv2 S hS
      have := card_common_rook (C := C) hq S hS
      rw [hL, hUS, card_units] at *
      change _ < #(commonNbrs (rookG C q) S ∩ C)
      omega)
  -- the middle vertices
  have h0 : ∀ i < L, f i 0 = xs i := fun i hi => (hemb i hi).1 0 (by norm_num)
  have h1 : ∀ i < L, f i 1 = ys i := fun i hi => (hemb i hi).1 1 (by norm_num)
  have hs : ∀ u, u ≤ 2 → u ∈ supp pathA := by
    intro u hu
    refine mem_supp.2 ?_
    interval_cases u
    · exact ⟨s(0, 2), by simp [pathA], Sym2.mem_mk_left _ _⟩
    · exact ⟨s(2, 1), by simp [pathA], Sym2.mem_mk_right _ _⟩
    · exact ⟨s(0, 2), by simp [pathA], Sym2.mem_mk_right _ _⟩
  have hwC : ∀ i < L, f i 2 ∈ C := fun i hi => (hemb i hi).2.1 2 (hs 2 le_rfl) le_rfl
  have hinj : ∀ i < L, ∀ u ≤ 2, ∀ v ≤ 2, f i u = f i v → u = v := fun i hi u hu v hv h =>
    (hemb i hi).2.2.1 u (hs u hu) v (hs v hv) h
  have hxw : ∀ i < L, xs i ≠ f i 2 := fun i hi h => by
    rw [← h0 i hi] at h
    exact absurd (hinj i hi 0 (by norm_num) 2 le_rfl h) (by norm_num)
  have hwy : ∀ i < L, f i 2 ≠ ys i := fun i hi h => by
    rw [← h1 i hi] at h
    exact absurd (hinj i hi 2 le_rfl 1 (by norm_num) h) (by norm_num)
  have hadj : ∀ i < L, ∀ e ∈ pathA, Sym2.map (f i) e ∈ (rookG C q).edgeFinset :=
    fun i hi => (hemb i hi).2.2.2
  have hrc : ∀ a b, a ∈ C → b ∈ C → s(a, b) ∈ (rookG C q).edgeFinset →
      a ≠ b ∧ (rRow C q a = rRow C q b ∨ rCol C q a = rCol C q b) := by
    intro a b ha hb h
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h
    obtain ⟨hne, h | h | h⟩ := h
    · exact absurd ha h
    · exact absurd hb h
    · exact ⟨hne, h⟩
  have he1 : ∀ i < L, s(xs i, f i 2) ∈ (rookG C q).edgeFinset := fun i hi => by
    have := hadj i hi s(0, 2) (by simp [pathA])
    rwa [Sym2.map_mk, h0 i hi] at this
  have he2 : ∀ i < L, s(f i 2, ys i) ∈ (rookG C q).edgeFinset := fun i hi => by
    have := hadj i hi s(2, 1) (by simp [pathA])
    rwa [Sym2.map_mk, h1 i hi] at this
  set E := (range L).biUnion fun i => ({(xs i, f i 2), (f i 2, ys i)} : Finset (W × W)) with hE
  refine ⟨E, fun e he => ?_, fun v => ?_⟩
  · obtain ⟨i, hi, he⟩ := mem_biUnion.1 he
    have hi := mem_range.1 hi
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl
    · exact ⟨(hxs i hi).1, hwC i hi, (hrc _ _ (hxs i hi).1 (hwC i hi) (he1 i hi))⟩
    · exact ⟨hwC i hi, (hys i hi).1, (hrc _ _ (hwC i hi) (hys i hi).1 (he2 i hi))⟩
  -- counting
  have hpd : ((range L : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun i => ({(xs i, f i 2), (f i 2, ys i)} : Finset (W × W)) := by
    intro i hi i' hi' hne
    have hi := mem_range.1 (mem_coe.1 hi)
    have hi' := mem_range.1 (mem_coe.1 hi')
    refine disjoint_left.2 fun p hp hp' => ?_
    have hmem : ∀ j < L, p ∈ ({(xs j, f j 2), (f j 2, ys j)} : Finset (W × W)) →
        s(p.1, p.2) ∈ pathA.image (Sym2.map (f j)) := by
      intro j hj hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact mem_image.2 ⟨s(0, 2), by simp [pathA], by rw [Sym2.map_mk, h0 j hj]⟩
      · exact mem_image.2 ⟨s(2, 1), by simp [pathA], by rw [Sym2.map_mk, h1 j hj]⟩
    exact disjoint_left.1 (hdisjE i hi i' hi' hne) (hmem i hi hp) (hmem i' hi' hp')
  have hcount : ∀ P : W × W → Prop, ∀ [DecidablePred P], #(E.filter P) =
      ∑ i ∈ range L, ((if P (xs i, f i 2) then 1 else 0) + (if P (f i 2, ys i) then 1 else 0)) := by
    intro P _
    rw [hE, filter_biUnion, card_biUnion (fun i hi i' hi' hne => (hpd hi hi' hne).mono
      (filter_subset _ _) (filter_subset _ _))]
    refine sum_congr rfl fun i hi => ?_
    have hne : (xs i, f i 2) ≠ (f i 2, ys i) := fun h =>
      hxw i (mem_range.1 hi) (congrArg Prod.fst h)
    exact card_filter_pair hne P
  rw [hcount, hcount, sum_add_distrib, sum_add_distrib]
  simp only [← card_filter]
  have e1 := hcx v
  have e2 := hcy v
  omega

end BKLOT
