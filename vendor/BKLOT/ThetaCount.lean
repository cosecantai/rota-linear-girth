/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Theta

/-!
# Counting in `θ` (Proposition 10.4 of BKLOT, for triangles, on `ℕ`)

For a set `S` of blocks, `mult S` is the multigraph on `K₃(k)` counting the blocks of each edge.
A vertex `w` of `K₃(k)` has, for every vertex `u` of `K₃(k)`, exactly `(mult S).val w u` neighbours
labelled `u` in `Th S` (one in each block of the edge `wu`), and a private vertex has the neighbours
of the template. The ordered pairs of adjacent vertices labelled `α` and `β`, for `α` and `β` in
different parts and classes, are counted block by block from the template (10.4): their number is
the number of blocks between the two parts plus `(mult S).val α β`.
-/

@[expose] public section

open Finset

namespace BKLOT

namespace Theta

variable {k : ℕ}

/-- The multigraph counting the blocks of `S` on each edge. -/
def mult (S : Finset ((KVert k × KVert k) × ℕ)) : MG k := fun e => #(S.filter fun p => p.1 = e)

/-- The blocks of `S` are on edges with increasing classes. -/
def Ord (S : Finset ((KVert k × KVert k) × ℕ)) : Prop := ∀ p ∈ S, p.1.1.2 < p.1.2.2

theorem Ord.ok {S : Finset ((KVert k × KVert k) × ℕ)} (h : Ord S) : Ok S :=
  fun p hp => (h p hp).ne

theorem val_mult {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ord S) (w u : KVert k) :
    (mult S).val w u = mult S (w, u) + mult S (u, w) := by
  have hz : ∀ v v' : KVert k, ¬ v.2 < v'.2 → mult S (v, v') = 0 := by
    intro v v' h
    refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp hpe => h ?_)
    have := hS p hp
    rwa [hpe] at this
  unfold MG.val
  split_ifs with h1 h2
  · rw [hz u w (by omega), Nat.add_zero]
  · rw [hz w u (by omega), Nat.zero_add]
  · rw [hz w u h1, hz u w h2]

theorem blab_cpy1 (e : KVert k × KVert k) : blab e (cpy (same e) 1 e.2.2) = e.2 := by
  unfold blab
  rw [side_cpy, tcl_cpy]
  by_cases h : same e = true
  · have : e.1.1 = e.2.1 := of_decide_eq_true h
    simp [h, this]
  · simp [h]

theorem blab_cpy0 (e : KVert k × KVert k) : blab e (cpy (same e) 0 e.1.2) = e.1 := by
  unfold blab
  rw [side_cpy, tcl_cpy]
  by_cases h : same e = true <;> simp [h]

/-- The neighbours of a private vertex. -/
theorem ncnt_base {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ok S)
    {p : (KVert k × KVert k) × ℕ} (hp : p ∈ S) {a : Fin 8} (ha : 2 ≤ a.val)
    (Q : ℕ → Prop) [DecidablePred Q] (R : KVert k → Prop) [DecidablePred R]
    (hQ : ∀ y ∈ supp (Th S), ∀ v, glab (k := k) y = some v → (Q y ↔ R v)) :
    #((supp (Th S)).filter fun y => s(base p.1 p.2 + a.val, y) ∈ Th S ∧ Q y) =
      #(univ.filter fun b => s(a, b) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧ R (blab p.1 b)) := by
  have hset : ((supp (Th S)).filter fun y => s(base p.1 p.2 + a.val, y) ∈ Th S ∧ Q y) =
      (univ.filter fun b => s(a, b) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧ R (blab p.1 b)).image
        (loc p.1 p.2) := by
    ext y
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hys, hy, hQy⟩
      rw [Sym2.eq_swap] at hy
      obtain ⟨-, u', hu', rfl⟩ := edge_block ha hy
      exact ⟨u', ⟨hu', (hQ _ hys _ (glab_loc _ _ _)).1 hQy⟩, rfl⟩
    · rintro ⟨b, ⟨hb, hR⟩, rfl⟩
      have hmem : s(base p.1 p.2 + a.val, loc p.1 p.2 b) ∈ Th S := by
        rw [← loc_big (c := p.2) (e := p.1) ha]
        exact mk_mem_Th hp hb
      have hys := mem_supp.2 ⟨_, hmem, Sym2.mem_mk_right _ _⟩
      exact ⟨hys, hmem, (hQ _ hys _ (glab_loc _ _ _)).2 hR⟩
  rw [hset, card_image_of_injective _ fun a b h => loc_inj (hS p hp) h]

/-- The neighbours of a vertex of `K₃(k)`. -/
theorem ncnt_kv {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ord S) (w : KVert k)
    (Q : ℕ → Prop) [DecidablePred Q] (R : KVert k → Prop) [DecidablePred R]
    (hQ : ∀ y ∈ supp (Th S), ∀ v, glab (k := k) y = some v → (Q y ↔ R v)) :
    #((supp (Th S)).filter fun y => s(kv w, y) ∈ Th S ∧ Q y) =
      ∑ u ∈ univ.filter R, (mult S).val w u := by
  classical
  set g₁ : (KVert k × KVert k) × ℕ → ℕ := fun p => loc p.1 p.2 (cpy (same p.1) 1 p.1.2.2)
  set g₂ : (KVert k × KVert k) × ℕ → ℕ := fun p => loc p.1 p.2 (cpy (same p.1) 0 p.1.1.2)
  have hg : ∀ (p p' : (KVert k × KVert k) × ℕ) (s s' : Fin 2) (j j' : Fin 3),
      loc p.1 p.2 (cpy (same p.1) s j) = loc p'.1 p'.2 (cpy (same p'.1) s' j') → p = p' := by
    intro p p' s s' j j' h
    rw [loc_big (two_le_cpy _ _ _), loc_big (two_le_cpy _ _ _)] at h
    obtain ⟨h1, h2, -⟩ := base_inj (Fin.isLt _) (Fin.isLt _) h
    exact Prod.ext h1 h2
  have hset : ((supp (Th S)).filter fun y => s(kv w, y) ∈ Th S ∧ Q y) =
      (S.filter fun p => p.1.1 = w ∧ R p.1.2).image g₁ ∪
        (S.filter fun p => p.1.2 = w ∧ R p.1.1).image g₂ := by
    ext y
    simp only [mem_filter, mem_union, mem_image]
    constructor
    · rintro ⟨hys, hy, hQy⟩
      obtain ⟨p, hp, ⟨hw, rfl⟩ | ⟨hw, rfl⟩⟩ := edge_kv hS.ok hy
      · refine Or.inl ⟨p, ⟨hp, hw, ?_⟩, rfl⟩
        rw [← blab_cpy1 p.1]
        exact (hQ _ hys _ (glab_loc _ _ _)).1 hQy
      · refine Or.inr ⟨p, ⟨hp, hw, ?_⟩, rfl⟩
        rw [← blab_cpy0 p.1]
        exact (hQ _ hys _ (glab_loc _ _ _)).1 hQy
    · rintro (⟨p, ⟨hp, rfl, hR⟩, rfl⟩ | ⟨p, ⟨hp, rfl, hR⟩, rfl⟩)
      · have hmem : s(kv p.1.1, g₁ p) ∈ Th S := by
          rw [← loc_zero p.1 p.2]
          exact mk_mem_Th hp ((tmpl_nbr0 _ _ _ (hS p hp).ne _).2 rfl)
        have hys := mem_supp.2 ⟨_, hmem, Sym2.mem_mk_right _ _⟩
        exact ⟨hys, hmem, (hQ _ hys _ (glab_loc _ _ _)).2 (by rw [blab_cpy1]; exact hR)⟩
      · have hmem : s(kv p.1.2, g₂ p) ∈ Th S := by
          rw [← loc_one p.1 p.2]
          exact mk_mem_Th hp ((tmpl_nbr1 _ _ _ (hS p hp).ne _).2 rfl)
        have hys := mem_supp.2 ⟨_, hmem, Sym2.mem_mk_right _ _⟩
        exact ⟨hys, hmem, (hQ _ hys _ (glab_loc _ _ _)).2 (by rw [blab_cpy0]; exact hR)⟩
  have hdisj : Disjoint ((S.filter fun p => p.1.1 = w ∧ R p.1.2).image g₁)
      ((S.filter fun p => p.1.2 = w ∧ R p.1.1).image g₂) := by
    refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
    obtain ⟨p', hp', h⟩ := mem_image.1 hy'
    have hpp : p' = p := hg _ _ _ _ _ _ h
    have h1 := (mem_filter.1 hp).2.1
    have h2 := (mem_filter.1 hp').2.1
    rw [hpp] at h2
    exact (hS p (mem_filter.1 hp).1).ne (by rw [h1, h2])
  rw [hset, card_union_of_disjoint hdisj,
    card_image_of_injOn fun p _ p' _ h => hg _ _ _ _ _ _ h,
    card_image_of_injOn fun p _ p' _ h => hg _ _ _ _ _ _ h]
  -- count the blocks fiberwise
  have hf₁ : #(S.filter fun p => p.1.1 = w ∧ R p.1.2) = ∑ u ∈ univ.filter R, mult S (w, u) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.1.2) (t := univ.filter R)
      fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩]
    refine sum_congr rfl fun u hu => congrArg card ?_
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hp, h1, -⟩, h2⟩
      exact ⟨hp, Prod.ext h1 h2⟩
    · rintro ⟨hp, hpe⟩
      exact ⟨⟨hp, by rw [hpe], by rw [hpe]; exact (mem_filter.1 hu).2⟩, by rw [hpe]⟩
  have hf₂ : #(S.filter fun p => p.1.2 = w ∧ R p.1.1) = ∑ u ∈ univ.filter R, mult S (u, w) := by
    rw [card_eq_sum_card_fiberwise (f := fun p => p.1.1) (t := univ.filter R)
      fun p hp => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hp).2.2⟩]
    refine sum_congr rfl fun u hu => congrArg card ?_
    ext p
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hp, h1, -⟩, h2⟩
      exact ⟨hp, Prod.ext h2 h1⟩
    · rintro ⟨hp, hpe⟩
      exact ⟨⟨hp, by rw [hpe], by rw [hpe]; exact (mem_filter.1 hu).2⟩, by rw [hpe]⟩
  rw [hf₁, hf₂, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => (val_mult hS w u).symm

/-! ### Ordered pairs of adjacent vertices -/

/-- The ordered pairs of adjacent vertices, block by block. -/
theorem pairs_Th {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ok S)
    (Q₁ Q₂ : ℕ → Prop) [DecidablePred Q₁] [DecidablePred Q₂]
    (R₁ R₂ : KVert k → Prop) [DecidablePred R₁] [DecidablePred R₂]
    (hQ₁ : ∀ y ∈ supp (Th S), ∀ v, glab (k := k) y = some v → (Q₁ y ↔ R₁ v))
    (hQ₂ : ∀ y ∈ supp (Th S), ∀ v, glab (k := k) y = some v → (Q₂ y ↔ R₂ v)) :
    #((supp (Th S) ×ˢ supp (Th S)).filter fun q => s(q.1, q.2) ∈ Th S ∧ Q₁ q.1 ∧ Q₂ q.2) =
      ∑ p ∈ S, #(univ.filter fun ab : Fin 8 × Fin 8 =>
        s(ab.1, ab.2) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧ R₁ (blab p.1 ab.1) ∧
          R₂ (blab p.1 ab.2)) := by
  have hset : ((supp (Th S) ×ˢ supp (Th S)).filter fun q => s(q.1, q.2) ∈ Th S ∧ Q₁ q.1 ∧ Q₂ q.2) =
      S.biUnion fun p => (univ.filter fun ab : Fin 8 × Fin 8 =>
        s(ab.1, ab.2) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧ R₁ (blab p.1 ab.1) ∧
          R₂ (blab p.1 ab.2)).image fun ab => (loc p.1 p.2 ab.1, loc p.1 p.2 ab.2) := by
    ext ⟨x, y⟩
    constructor
    · intro hq
      obtain ⟨hq, hxy, hx, hy⟩ := mem_filter.1 hq
      obtain ⟨hxs, hys⟩ := mem_product.1 hq
      dsimp only at hxs hys hxy hx hy
      obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hxy
      obtain ⟨a, b, hab, hz⟩ := mem_blk.1 hz
      refine mem_biUnion.2 ⟨p, hp, ?_⟩
      rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1] at hxs hx
        rw [h2] at hys hy
        refine mem_image.2 ⟨(a, b), mem_filter.2 ⟨mem_univ _, hab,
          (hQ₁ _ hxs _ (glab_loc _ _ _)).1 hx, (hQ₂ _ hys _ (glab_loc _ _ _)).1 hy⟩, ?_⟩
        rw [h1, h2]
      · rw [h1] at hxs hx
        rw [h2] at hys hy
        have hba : s(b, a) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 := by
          rw [Sym2.eq_swap]; exact hab
        refine mem_image.2 ⟨(b, a), mem_filter.2 ⟨mem_univ _, hba,
          (hQ₁ _ hxs _ (glab_loc _ _ _)).1 hx, (hQ₂ _ hys _ (glab_loc _ _ _)).1 hy⟩, ?_⟩
        rw [h1, h2]
    · intro hq
      obtain ⟨p, hp, hq⟩ := mem_biUnion.1 hq
      obtain ⟨⟨a, b⟩, hab, hq⟩ := mem_image.1 hq
      obtain ⟨-, hab, hx, hy⟩ := mem_filter.1 hab
      rw [← hq]
      have hmem := mk_mem_Th hp hab
      have hxs := mem_supp.2 ⟨_, hmem, Sym2.mem_mk_left _ _⟩
      have hys := mem_supp.2 ⟨_, hmem, Sym2.mem_mk_right _ _⟩
      exact mem_filter.2 ⟨mem_product.2 ⟨hxs, hys⟩, hmem,
        (hQ₁ _ hxs _ (glab_loc _ _ _)).2 hx, (hQ₂ _ hys _ (glab_loc _ _ _)).2 hy⟩
  rw [hset, card_biUnion]
  · refine sum_congr rfl fun p hp => card_image_of_injective _ fun ab ab' h => ?_
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    exact Prod.ext (loc_inj (hS p hp) h1) (loc_inj (hS p hp) h2)
  · intro p hp p' hp' hne
    refine disjoint_left.2 fun q hq hq' => hne ?_
    obtain ⟨ab, hab, rfl⟩ := mem_image.1 hq
    obtain ⟨ab', -, h⟩ := mem_image.1 hq'
    have h := And.intro (congrArg Prod.fst h) (congrArg Prod.snd h)
    have hbig := tmpl_big _ _ _ _ _ (mem_filter.1 hab).2.1
    have key : ∀ (a a' : Fin 8), 2 ≤ a.val → loc p'.1 p'.2 a' = loc p.1 p.2 a → p' = p := by
      intro a a' ha h
      rw [loc_big ha] at h
      rcases loc_small_or p'.1 p'.2 a' with ⟨-, h'⟩ | ⟨-, h'⟩
      · have := base_ge p.1 p.2; omega
      · rw [h'] at h
        obtain ⟨h1, h2, -⟩ := base_inj a'.isLt a.isLt h
        exact Prod.ext h1 h2
    rcases hbig with ha | hb
    · exact (key _ _ ha h.1).symm
    · exact (key _ _ hb h.2).symm

theorem side_ne_zero {u : Fin 8} (h : side false u ≠ 0) : side false u = 1 := by
  revert u; decide

/-- **(10.4)** for one block: the ordered pairs labelled `α`, `β` (different parts and classes). -/
theorem blockCount {e : KVert k × KVert k} (he : e.1.2 ≠ e.2.2) {α β : KVert k}
    (hp : α.1 ≠ β.1) (hc : α.2 ≠ β.2) :
    #(univ.filter fun ab : Fin 8 × Fin 8 => s(ab.1, ab.2) ∈ tmpl (same e) e.1.2 e.2.2 ∧
        blab e ab.1 = α ∧ blab e ab.2 = β) =
      (if e.1.1 = α.1 ∧ e.2.1 = β.1 then 1 else 0) + (if e.1.1 = β.1 ∧ e.2.1 = α.1 then 1 else 0) +
        (if e = (α, β) then 1 else 0) + (if e = (β, α) then 1 else 0) := by
  obtain ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩ := e
  obtain ⟨a₁, a₂⟩ := α
  obtain ⟨b₁, b₂⟩ := β
  simp only at he hp hc ⊢
  by_cases hs : same ((i₁, j₁), (i₂, j₂)) = true
  · have hi : i₁ = i₂ := of_decide_eq_true hs
    subst hi
    have h0 : (univ.filter fun ab : Fin 8 × Fin 8 => s(ab.1, ab.2) ∈ tmpl (same ((i₁, j₁), (i₁, j₂)))
        j₁ j₂ ∧ blab ((i₁, j₁), (i₁, j₂)) ab.1 = (a₁, a₂) ∧
          blab ((i₁, j₁), (i₁, j₂)) ab.2 = (b₁, b₂)) = ∅ := by
      refine filter_eq_empty_iff.2 fun ab _ h => hp ?_
      obtain ⟨-, h1, h2⟩ := h
      simp only [blab, hs, side, if_true, Prod.mk.injEq] at h1 h2
      rw [← h1.1, ← h2.1]
    rw [h0, card_empty]
    simp only [Prod.mk.injEq]
    have c1 : ¬ (i₁ = a₁ ∧ i₁ = b₁) := fun h => hp (h.1.symm.trans h.2)
    have c2 : ¬ (i₁ = b₁ ∧ i₁ = a₁) := fun h => hp (h.2.symm.trans h.1)
    have c3 : ¬ ((i₁ = a₁ ∧ j₁ = a₂) ∧ i₁ = b₁ ∧ j₂ = b₂) := fun h => hp (h.1.1.symm.trans h.2.1)
    have c4 : ¬ ((i₁ = b₁ ∧ j₁ = b₂) ∧ i₁ = a₁ ∧ j₂ = a₂) := fun h => hp (h.2.1.symm.trans h.1.1)
    simp only [c1, c2, c3, c4, if_false, Nat.add_zero]
  · have hs' : same ((i₁, j₁), (i₂, j₂)) = false := by simpa using hs
    have hi : i₁ ≠ i₂ := fun h => hs (decide_eq_true h)
    have hbl : ∀ u : Fin 8, blab ((i₁, j₁), (i₂, j₂)) u =
        (if side false u = 0 then i₁ else i₂, tcl j₁ j₂ u) := by
      intro u; simp [blab, hs']
    simp only [hs', hbl, Prod.mk.injEq]
    by_cases hA : i₁ = a₁ ∧ i₂ = b₁
    · obtain ⟨rfl, rfl⟩ := hA
      rw [filter_congr (q := fun ab : Fin 8 × Fin 8 => s(ab.1, ab.2) ∈ tmpl false j₁ j₂ ∧
          side false ab.1 = 0 ∧ tcl j₁ j₂ ab.1 = a₂ ∧ side false ab.2 = 1 ∧ tcl j₁ j₂ ab.2 = b₂)]
      · rw [tmpl_count01 j₁ j₂ he a₂ b₂ hc]
        by_cases h2 : a₂ = j₁ ∧ b₂ = j₂
        · obtain ⟨rfl, rfl⟩ := h2
          simp [hi]
        · have : ¬ (j₁ = a₂ ∧ j₂ = b₂) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
          simp [h2, this, hi, hi.symm]
      · intro ab _
        constructor
        · rintro ⟨h0, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
          refine ⟨h0, ?_, h2, ?_, h4⟩
          · by_contra h; rw [if_neg h] at h1; exact hi h1.symm
          · by_contra h; rw [if_pos (by_contra fun h' => h (side_ne_zero h'))] at h3; exact hi h3
        · rintro ⟨h0, h1, h2, h3, h4⟩
          refine ⟨h0, ⟨by rw [if_pos h1], h2⟩, ⟨by rw [h3]; simp, h4⟩⟩
    · by_cases hB : i₁ = b₁ ∧ i₂ = a₁
      · obtain ⟨rfl, rfl⟩ := hB
        rw [filter_congr (q := fun ab : Fin 8 × Fin 8 => s(ab.1, ab.2) ∈ tmpl false j₁ j₂ ∧
            side false ab.1 = 1 ∧ tcl j₁ j₂ ab.1 = a₂ ∧ side false ab.2 = 0 ∧ tcl j₁ j₂ ab.2 = b₂)]
        · rw [tmpl_count10 j₁ j₂ he a₂ b₂ hc]
          by_cases h2 : a₂ = j₂ ∧ b₂ = j₁
          · obtain ⟨rfl, rfl⟩ := h2
            simp [hi, hi.symm]
          · have : ¬ (j₁ = b₂ ∧ j₂ = a₂) := fun h => h2 ⟨h.2.symm, h.1.symm⟩
            simp [h2, this, hi, hi.symm]
        · intro ab _
          constructor
          · rintro ⟨h0, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
            refine ⟨h0, ?_, h2, ?_, h4⟩
            · by_contra h; rw [if_pos (by_contra fun h' => h (side_ne_zero h'))] at h1; exact hi h1
            · by_contra h; rw [if_neg h] at h3; exact hi h3.symm
          · rintro ⟨h0, h1, h2, h3, h4⟩
            refine ⟨h0, ⟨by rw [h1]; simp, h2⟩, ⟨by rw [if_pos h3], h4⟩⟩
      · have h0 : (univ.filter fun ab : Fin 8 × Fin 8 => s(ab.1, ab.2) ∈ tmpl false j₁ j₂ ∧
            ((if side false ab.1 = 0 then i₁ else i₂) = a₁ ∧ tcl j₁ j₂ ab.1 = a₂) ∧
              ((if side false ab.2 = 0 then i₁ else i₂) = b₁ ∧ tcl j₁ j₂ ab.2 = b₂)) = ∅ := by
          refine filter_eq_empty_iff.2 fun ab _ h => ?_
          obtain ⟨-, ⟨h1, -⟩, ⟨h2, -⟩⟩ := h
          split_ifs at h1 h2 <;> subst h1 <;> subst h2 <;> simp_all
        rw [h0, card_empty]
        split_ifs <;> simp_all

/-- The number of blocks between the parts `i` and `i'`. -/
def Epart (M : MG k) (i i' : Fin k) : ℕ :=
  ∑ e ∈ univ.filter (fun e : KVert k × KVert k => e.1.1 = i ∧ e.2.1 = i'), M e +
    ∑ e ∈ univ.filter (fun e : KVert k × KVert k => e.1.1 = i' ∧ e.2.1 = i), M e

theorem sum_blocks (S : Finset ((KVert k × KVert k) × ℕ)) (f : KVert k × KVert k → ℕ) :
    ∑ p ∈ S, f p.1 = ∑ e, mult S e * f e := by
  rw [← sum_fiberwise S Prod.fst (fun p => f p.1)]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2], sum_const, smul_eq_mul]
  rfl

/-- **(10.4)**: the ordered pairs of adjacent vertices labelled `α`, `β` (different parts and
classes) are the blocks between the two parts plus the blocks on the edge `αβ`. -/
theorem pairs_count {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ord S) {α β : KVert k}
    (hp : α.1 ≠ β.1) (hc : α.2 ≠ β.2) :
    ∑ p ∈ S, #(univ.filter fun ab : Fin 8 × Fin 8 =>
        s(ab.1, ab.2) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧ blab p.1 ab.1 = α ∧
          blab p.1 ab.2 = β) =
      Epart (mult S) α.1 β.1 + (mult S).val α β := by
  set h : KVert k × KVert k → ℕ := fun e =>
    (if e.1.1 = α.1 ∧ e.2.1 = β.1 then 1 else 0) + (if e.1.1 = β.1 ∧ e.2.1 = α.1 then 1 else 0) +
      (if e = (α, β) then 1 else 0) + (if e = (β, α) then 1 else 0) with hh
  calc _ = ∑ p ∈ S, h p.1 := sum_congr rfl fun p hp' => blockCount (hS p hp').ne hp hc
    _ = ∑ e, mult S e * h e := sum_blocks S h
    _ = _ := by
      simp only [hh, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq',
        mem_univ, if_true]
      rw [← sum_filter, ← sum_filter, val_mult hS]
      unfold Epart
      omega

/-! ### The blocks of a range of multiplicities -/

/-- The edges of `K₃(k)`, with increasing classes. -/
def kE : Finset (KVert k × KVert k) := univ.filter fun e => e.1.2 < e.2.2

/-- The blocks `(e, c)` with `lo e ≤ c < hi e`. -/
def bl (lo hi : MG k) : Finset ((KVert k × KVert k) × ℕ) :=
  kE.biUnion fun e => (Ico (lo e) (hi e)).image fun c => (e, c)

theorem mem_bl {lo hi : MG k} {p : (KVert k × KVert k) × ℕ} :
    p ∈ bl lo hi ↔ p.1.1.2 < p.1.2.2 ∧ lo p.1 ≤ p.2 ∧ p.2 < hi p.1 := by
  obtain ⟨e, c⟩ := p
  simp only [bl, kE, mem_biUnion, mem_filter, mem_univ, true_and, mem_image, mem_Ico,
    Prod.mk.injEq]
  constructor
  · rintro ⟨e', he', c', hc', rfl, rfl⟩
    exact ⟨he', hc'⟩
  · rintro ⟨he, hc⟩
    exact ⟨e, he, c, hc, rfl, rfl⟩

theorem ord_bl (lo hi : MG k) : Ord (bl lo hi) := fun _ hp => (mem_bl.1 hp).1

theorem mult_bl (lo hi : MG k) (e : KVert k × KVert k) :
    mult (bl lo hi) e = if e.1.2 < e.2.2 then hi e - lo e else 0 := by
  unfold mult
  split_ifs with he
  · rw [← Nat.card_Ico (lo e) (hi e)]
    refine card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_) (fun c hc => ?_)
    · obtain ⟨hp1, hpe⟩ := mem_filter.1 hp
      obtain ⟨-, h1, h2⟩ := mem_bl.1 hp1
      rw [hpe] at h1 h2
      exact mem_Ico.2 ⟨h1, h2⟩
    · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) h
    · exact ⟨(e, c), mem_filter.2 ⟨mem_bl.2 ⟨he, (mem_Ico.1 hc).1, (mem_Ico.1 hc).2⟩, rfl⟩, rfl⟩
  · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun p hp hpe => he ?_)
    rw [← hpe]
    exact (mem_bl.1 hp).1

theorem val_mult_bl (lo hi : MG k) (w u : KVert k) :
    (mult (bl lo hi)).val w u = (hi - lo).val w u := by
  unfold MG.val
  simp only [mult_bl, Pi.sub_apply]
  split_ifs <;> first | rfl | omega

theorem bl_disjoint {lo mid hi : MG k} : Disjoint (bl lo mid) (bl mid hi) := by
  refine disjoint_left.2 fun p hp hp' => ?_
  obtain ⟨-, -, h1⟩ := mem_bl.1 hp
  obtain ⟨-, h2, -⟩ := mem_bl.1 hp'
  omega

theorem bl_union {lo mid hi : MG k} (h₁ : lo ≤ mid) (h₂ : mid ≤ hi) :
    bl lo mid ∪ bl mid hi = bl lo hi := by
  ext p
  simp only [mem_union, mem_bl]
  have h1 : lo p.1 ≤ mid p.1 := h₁ p.1
  have h2 : mid p.1 ≤ hi p.1 := h₂ p.1
  constructor
  · intro h; omega
  · intro h; omega

theorem bl_mono {lo hi lo' hi' : MG k} (h₁ : lo' ≤ lo) (h₂ : hi ≤ hi') :
    bl lo hi ⊆ bl lo' hi' := by
  intro p hp
  rw [mem_bl] at hp ⊢
  have h1 : lo' p.1 ≤ lo p.1 := h₁ p.1
  have h2 : hi p.1 ≤ hi' p.1 := h₂ p.1
  omega

theorem card_bl_le (N : ℕ) : #(bl (k := k) 0 (fun _ => N)) ≤ 9 * k ^ 2 * N := by
  unfold bl
  refine card_biUnion_le.trans ?_
  calc ∑ e ∈ kE, #((Ico ((0 : MG k) e) N).image fun c => (e, c))
      ≤ ∑ _e ∈ kE (k := k), N := sum_le_sum fun e _ => card_image_le.trans (by simp)
    _ ≤ ∑ _e ∈ (univ : Finset (KVert k × KVert k)), N := sum_le_sum_of_subset (subset_univ _)
    _ = 9 * k ^ 2 * N := by
        rw [sum_const, smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin]
        ring

end Theta

end BKLOT
