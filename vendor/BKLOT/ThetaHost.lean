/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ThetaCount
public import BKLOT.Excess

/-!
# A copy of `θ(K(N))` in the host (Proposition 10.4 of BKLOT, for triangles)

Let `f` embed the blocks `S₀` of `θ` into the host `W`, injectively on the support and sending every
vertex into the cell of its label. For blocks `S ⊆ S₀`, the image `J S` of `Th S`:
* has, at every host vertex, as many neighbours in a set as `Th S` has at the preimage
  (`dg_image`), so it is `K₃`-divisible when `mult S` is (Proposition 10.4(i));
* has `Epart (mult S) i₁ i₂ + (mult S).val α β` edges between the cells `α`, `β` in different parts
  and classes (Proposition 10.4(ii)).
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### Transfer along a map injective on the support -/

theorem nbIn_image {A : Finset (Sym2 ℕ)} {f : ℕ → W}
    (hinj : ∀ x ∈ supp A, ∀ y ∈ supp A, f x = f y → x = y) {x : ℕ} (hx : x ∈ supp A)
    (T : Finset W) :
    nbIn (A.image (Sym2.map f)) (f x) T =
      ((supp A).filter fun y => s(x, y) ∈ A ∧ f y ∈ T).image f := by
  ext z
  simp only [mem_nbIn, mem_image, mem_filter]
  constructor
  · rintro ⟨hz, w, hw, hwz⟩
    induction w using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk] at hwz
      have ha : a ∈ supp A := mem_supp.2 ⟨_, hw, Sym2.mem_mk_left _ _⟩
      have hb : b ∈ supp A := mem_supp.2 ⟨_, hw, Sym2.mem_mk_right _ _⟩
      rcases Sym2.eq_iff.1 hwz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have := hinj a ha x hx h1
        subst this
        exact ⟨b, ⟨hb, hw, h2 ▸ hz⟩, h2⟩
      · have := hinj b hb x hx h2
        subst this
        exact ⟨a, ⟨ha, by rwa [Sym2.eq_swap], h1 ▸ hz⟩, h1⟩
  · rintro ⟨y, ⟨-, hxy, hT⟩, rfl⟩
    exact ⟨hT, _, hxy, Sym2.map_mk _ _ _⟩

/-- Degrees transfer along a map injective on the support. -/
theorem dg_image {A : Finset (Sym2 ℕ)} {f : ℕ → W}
    (hinj : ∀ x ∈ supp A, ∀ y ∈ supp A, f x = f y → x = y) {x : ℕ} (hx : x ∈ supp A)
    (T : Finset W) :
    dg (A.image (Sym2.map f)) (f x) T = #((supp A).filter fun y => s(x, y) ∈ A ∧ f y ∈ T) := by
  unfold dg
  rw [nbIn_image hinj hx, card_image_of_injOn fun a ha b hb h =>
    hinj a (mem_filter.1 ha).1 b (mem_filter.1 hb).1 h]

/-- A host vertex outside the image of the support has no neighbours. -/
theorem dg_image_out {A : Finset (Sym2 ℕ)} {f : ℕ → W} {z : W} (hz : ∀ x ∈ supp A, f x ≠ z)
    (T : Finset W) : dg (A.image (Sym2.map f)) z T = 0 := by
  refine card_eq_zero.2 (eq_empty_of_forall_notMem fun t ht => ?_)
  obtain ⟨-, w, hw, hwz⟩ := mem_filter.1 ht |>.imp id fun h => mem_image.1 h
  induction w using Sym2.ind with
  | _ a b =>
    rw [Sym2.map_mk] at hwz
    rcases Sym2.eq_iff.1 hwz with ⟨h1, -⟩ | ⟨-, h2⟩
    · exact hz a (mem_supp.2 ⟨_, hw, Sym2.mem_mk_left _ _⟩) h1
    · exact hz b (mem_supp.2 ⟨_, hw, Sym2.mem_mk_right _ _⟩) h2

/-- Edge counts transfer along a map injective on the support. -/
theorem eAB_image {A : Finset (Sym2 ℕ)} {f : ℕ → W}
    (hinj : ∀ x ∈ supp A, ∀ y ∈ supp A, f x = f y → x = y) (X Y : Finset W) :
    eAB (A.image (Sym2.map f)) X Y =
      #((supp A ×ˢ supp A).filter fun q => s(q.1, q.2) ∈ A ∧ f q.1 ∈ X ∧ f q.2 ∈ Y) := by
  unfold eAB
  symm
  refine card_bij (fun q _ => (f q.1, f q.2)) (fun q hq => ?_) (fun q hq q' hq' h => ?_)
    (fun p hp => ?_)
  · obtain ⟨-, hA, hX, hY⟩ := mem_filter.1 hq
    exact mem_filter.2 ⟨mem_product.2 ⟨hX, hY⟩, mem_image.2 ⟨_, hA, Sym2.map_mk _ _ _⟩⟩
  · obtain ⟨hq, -⟩ := mem_filter.1 hq
    obtain ⟨hq', -⟩ := mem_filter.1 hq'
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (hinj _ (mem_product.1 hq).1 _ (mem_product.1 hq').1 h.1)
      (hinj _ (mem_product.1 hq).2 _ (mem_product.1 hq').2 h.2)
  · obtain ⟨hp, hpA⟩ := mem_filter.1 hp
    obtain ⟨w, hw, hwp⟩ := mem_image.1 hpA
    induction w using Sym2.ind with
    | _ a b =>
      rw [Sym2.map_mk] at hwp
      have ha : a ∈ supp A := mem_supp.2 ⟨_, hw, Sym2.mem_mk_left _ _⟩
      have hb : b ∈ supp A := mem_supp.2 ⟨_, hw, Sym2.mem_mk_right _ _⟩
      rcases Sym2.eq_iff.1 hwp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · refine ⟨(a, b), mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, hw, ?_, ?_⟩, ?_⟩
        · rw [h1]; exact (mem_product.1 hp).1
        · rw [h2]; exact (mem_product.1 hp).2
        · rw [h1, h2]
      · refine ⟨(b, a), mem_filter.2 ⟨mem_product.2 ⟨hb, ha⟩, by rwa [Sym2.eq_swap], ?_, ?_⟩, ?_⟩
        · rw [h2]; exact (mem_product.1 hp).1
        · rw [h1]; exact (mem_product.1 hp).2
        · rw [h1, h2]

theorem supp_mono {A B : Finset (Sym2 ℕ)} (h : A ⊆ B) : supp A ⊆ supp B :=
  biUnion_subset_biUnion_of_subset_left _ h

namespace Theta

variable {k : ℕ} (part : W → Fin 3) (P : ℕ → Finset W)

/-- A labelled embedding of the blocks `S₀` of `θ` into the host. -/
structure IsEmb (S₀ : Finset ((KVert k × KVert k) × ℕ)) (f : ℕ → W) : Prop where
  inj : ∀ x ∈ supp (Th S₀), ∀ y ∈ supp (Th S₀), f x = f y → x = y
  lab : ∀ x ∈ supp (Th S₀), ∀ v, glab (k := k) x = some v → f x ∈ cell part P v

variable {part P}

theorem supp_cases {S : Finset ((KVert k × KVert k) × ℕ)} {x : ℕ} (hx : x ∈ supp (Th S)) :
    (∃ w : KVert k, x = kv w) ∨ ∃ p ∈ S, ∃ a : Fin 8, 2 ≤ a.val ∧ x = base p.1 p.2 + a.val := by
  obtain ⟨z, hz, hxz⟩ := mem_supp.1 hx
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hz
  obtain ⟨a, b, -, rfl⟩ := mem_blk.1 hz
  have key : ∀ u : Fin 8, x = loc p.1 p.2 u →
      (∃ w : KVert k, x = kv w) ∨ ∃ p ∈ S, ∃ a : Fin 8, 2 ≤ a.val ∧ x = base p.1 p.2 + a.val := by
    intro u hu
    rcases loc_cases p.1 p.2 u with ⟨-, h⟩ | ⟨-, h⟩ | ⟨h1, h⟩
    · exact Or.inl ⟨_, hu.trans h⟩
    · exact Or.inl ⟨_, hu.trans h⟩
    · exact Or.inr ⟨p, hp, u, h1, hu.trans h⟩
  rcases Sym2.mem_iff.1 hxz with rfl | rfl
  · exact key a rfl
  · exact key b rfl

theorem glab_some {S : Finset ((KVert k × KVert k) × ℕ)} {x : ℕ} (hx : x ∈ supp (Th S)) :
    ∃ v, glab (k := k) x = some v := by
  rcases supp_cases hx with ⟨w, rfl⟩ | ⟨p, -, a, ha, rfl⟩
  · exact ⟨w, glab_kv w⟩
  · exact ⟨_, glab_base p.1 p.2 ha⟩

variable {S₀ : Finset ((KVert k × KVert k) × ℕ)} {f : ℕ → W}

theorem IsEmb.mono (hf : IsEmb part P S₀ f) {S : Finset ((KVert k × KVert k) × ℕ)} (hS : S ⊆ S₀) :
    ∀ x ∈ supp (Th S), ∀ y ∈ supp (Th S), f x = f y → x = y :=
  fun x hx y hy => hf.inj x (supp_mono (Th_mono hS) hx) y (supp_mono (Th_mono hS) hy)

/-- Membership of the image of a labelled vertex in a cell. -/
theorem IsEmb.mem_cell_iff (hf : IsEmb part P S₀ f)
    (hcell : ∀ v v' : KVert k, v ≠ v' → Disjoint (cell part P v) (cell part P v'))
    {S : Finset ((KVert k × KVert k) × ℕ)} (hS : S ⊆ S₀) (α : KVert k) :
    ∀ y ∈ supp (Th S), ∀ v, glab (k := k) y = some v → (f y ∈ cell part P α ↔ v = α) := by
  intro y hy v hv
  have hfy := hf.lab y (supp_mono (Th_mono hS) hy) v hv
  constructor
  · intro h
    by_contra hne
    exact disjoint_left.1 (hcell v α hne) hfy h
  · rintro rfl; exact hfy

/-- Membership of the image of a labelled vertex in a class. -/
theorem IsEmb.mem_cls_iff (hf : IsEmb part P S₀ f) {S : Finset ((KVert k × KVert k) × ℕ)}
    (hS : S ⊆ S₀) (j : Fin 3) :
    ∀ y ∈ supp (Th S), ∀ v, glab (k := k) y = some v →
      (f y ∈ cls part univ j ↔ v.2 = j) := by
  intro y hy v hv
  have hfy := hf.lab y (supp_mono (Th_mono hS) hy) v hv
  have hpy : part (f y) = v.2 := part_of_mem_cls hfy
  simp only [cls, mem_filter, mem_univ, true_and, hpy]

/-- **Proposition 10.4(ii)**: the edges of a copy between the cells `α` and `β` in different parts
and classes. -/
theorem eAB_J (hS₀ : Ord S₀) (hf : IsEmb part P S₀ f)
    (hcell : ∀ v v' : KVert k, v ≠ v' → Disjoint (cell part P v) (cell part P v'))
    {S : Finset ((KVert k × KVert k) × ℕ)} (hS : S ⊆ S₀) {α β : KVert k} (hp : α.1 ≠ β.1)
    (hc : α.2 ≠ β.2) :
    eAB ((Th S).image (Sym2.map f)) (cell part P α) (cell part P β) =
      Epart (mult S) α.1 β.1 + (mult S).val α β := by
  classical
  have hO : Ord S := fun p hp => hS₀ p (hS hp)
  rw [eAB_image (hf.mono hS), pairs_Th hO.ok (fun y => f y ∈ cell part P α)
    (fun y => f y ∈ cell part P β) (· = α) (· = β) (hf.mem_cell_iff hcell hS α)
    (hf.mem_cell_iff hcell hS β)]
  exact pairs_count hO hp hc

theorem sum_filter_snd (g : KVert k → ℕ) (j : Fin 3) :
    ∑ u ∈ univ.filter (fun u : KVert k => u.2 = j), g u = ∑ i : Fin k, g (i, j) := by
  rw [sum_filter, Fintype.sum_prod_type]
  simp

/-- **Proposition 10.4(i)**, divisibility: a copy of `θ(I)` for a divisible `I` is divisible. -/
theorem dg_J_cls (hS₀ : Ord S₀) (hf : IsEmb part P S₀ f) {S : Finset ((KVert k × KVert k) × ℕ)}
    (hS : S ⊆ S₀) (hdiv : (mult S).Divisible) (z : W) (j j' : Fin 3) (hj : j ≠ part z)
    (hj' : j' ≠ part z) :
    dg ((Th S).image (Sym2.map f)) z (cls part univ j) =
      dg ((Th S).image (Sym2.map f)) z (cls part univ j') := by
  classical
  have hO : Ord S := fun p hp => hS₀ p (hS hp)
  by_cases hz : ∃ x ∈ supp (Th S), f x = z
  · obtain ⟨x, hx, rfl⟩ := hz
    rw [dg_image (hf.mono hS) hx, dg_image (hf.mono hS) hx]
    have hlab := hf.lab x (supp_mono (Th_mono hS) hx)
    rcases supp_cases hx with ⟨w, rfl⟩ | ⟨p, hp, a, ha, rfl⟩
    · have hpw : part (f (kv w)) = w.2 := part_of_mem_cls (hlab w (glab_kv w))
      rw [ncnt_kv hO w _ (·.2 = j) (hf.mem_cls_iff hS j),
        ncnt_kv hO w _ (·.2 = j') (hf.mem_cls_iff hS j'), sum_filter_snd, sum_filter_snd]
      exact hdiv w j j' (hpw ▸ hj) (hpw ▸ hj')
    · have hpa : part (f (base p.1 p.2 + a.val)) = tcl p.1.1.2 p.1.2.2 a :=
        part_of_mem_cls (hlab _ (glab_base p.1 p.2 ha))
      rw [ncnt_base hO.ok hp ha _ (·.2 = j) (hf.mem_cls_iff hS j),
        ncnt_base hO.ok hp ha _ (·.2 = j') (hf.mem_cls_iff hS j')]
      have hd := tmpl_div (same p.1) _ _ (hO p hp).ne a ha
      simp only [blab]
      rw [hpa] at hj hj'
      generalize tcl p.1.1.2 p.1.2.2 a = t at hj hj' hd
      have key : ∀ t j j' : Fin 3, j ≠ t → j' ≠ t → (j = t + 1 ∧ j' = t + 2) ∨
          (j = t + 2 ∧ j' = t + 1) ∨ j = j' := by decide
      rcases key t j j' hj hj' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
      · exact hd
      · exact hd.symm
      · rfl
  · push Not at hz
    rw [dg_image_out hz, dg_image_out hz]

/-- **Proposition 10.4(i)**, local balance: in a copy of `θ` for blocks with a constant number
`N` on every edge, every vertex has the same number of neighbours in the two other cells of its part. -/
theorem dg_J_cell (hS₀ : Ord S₀) (hf : IsEmb part P S₀ f)
    (hcell : ∀ v v' : KVert k, v ≠ v' → Disjoint (cell part P v) (cell part P v'))
    {S : Finset ((KVert k × KVert k) × ℕ)} (hS : S ⊆ S₀) {N : ℕ}
    (hN : ∀ w u : KVert k, w.2 ≠ u.2 → (mult S).val w u = N) {i : Fin k} {jz : Fin 3}
    (z : W) (hz : z ∈ cell part P (i, jz)) (j j' : Fin 3) (hj : j ≠ jz) (hj' : j' ≠ jz) :
    dg ((Th S).image (Sym2.map f)) z (cell part P (i, j)) =
      dg ((Th S).image (Sym2.map f)) z (cell part P (i, j')) := by
  classical
  have hO : Ord S := fun p hp => hS₀ p (hS hp)
  by_cases hz' : ∃ x ∈ supp (Th S), f x = z
  · obtain ⟨x, hx, rfl⟩ := hz'
    rw [dg_image (hf.mono hS) hx, dg_image (hf.mono hS) hx]
    have hlab := hf.lab x (supp_mono (Th_mono hS) hx)
    rcases supp_cases hx with ⟨w, rfl⟩ | ⟨p, hp, a, ha, rfl⟩
    · have hw : w = (i, jz) := by
        by_contra hne
        exact disjoint_left.1 (hcell w (i, jz) hne) (hlab w (glab_kv w)) hz
      subst hw
      rw [ncnt_kv hO _ _ (· = (i, j)) (hf.mem_cell_iff hcell hS _),
        ncnt_kv hO _ _ (· = (i, j')) (hf.mem_cell_iff hcell hS _)]
      simp only [filter_eq', mem_univ, if_true, sum_singleton]
      rw [hN _ _ (Ne.symm hj), hN _ _ (Ne.symm hj')]
    · have hb : blab p.1 a = (i, jz) := by
        by_contra hne
        exact disjoint_left.1 (hcell _ _ hne) (hlab _ (glab_base p.1 p.2 ha)) hz
      rw [ncnt_base hO.ok hp ha _ (· = (i, j)) (hf.mem_cell_iff hcell hS _),
        ncnt_base hO.ok hp ha _ (· = (i, j')) (hf.mem_cell_iff hcell hS _)]
      have hd := tmpl_loc (same p.1) _ _ (hO p hp).ne a ha
      -- a neighbour is in the part of `a` iff it is on the same side
      have hside : ∀ b : Fin 8, (blab p.1 b).1 = i ↔ side (same p.1) b = side (same p.1) a := by
        intro b
        have hi : (blab p.1 a).1 = i := by rw [hb]
        unfold blab at hi ⊢
        by_cases hs : same p.1 = true
        · have h0 : ∀ u, side (same p.1) u = 0 := fun u => by rw [hs]; rfl
          rw [h0 a, h0 b] at *
          exact ⟨fun _ => rfl, fun _ => hi⟩
        · have hne : p.1.1.1 ≠ p.1.2.1 := fun h => hs (decide_eq_true h)
          have hs' : same p.1 = false := by simpa using hs
          rw [hs'] at hi ⊢
          set g : Fin 2 → Fin k := fun t => if t = 0 then p.1.1.1 else p.1.2.1 with hgdef
          have hg : ∀ t t' : Fin 2, g t = g t' → t = t' := by
            intro t t'
            fin_cases t <;> fin_cases t' <;> simp [hgdef, hne, hne.symm]
          change g (side false b) = i ↔ side false b = side false a
          change g (side false a) = i at hi
          constructor
          · intro h; exact hg _ _ (h.trans hi.symm)
          · intro h; rw [h]; exact hi
      have hcb : ∀ (b : Fin 8) (jj : Fin 3), blab p.1 b = (i, jj) ↔
          side (same p.1) b = side (same p.1) a ∧ tcl p.1.1.2 p.1.2.2 b = jj := by
        intro b jj
        rw [Prod.ext_iff, hside]
        rfl
      have e1 : (univ.filter fun b : Fin 8 => s(a, b) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧
          blab p.1 b = (i, j)) = univ.filter fun b : Fin 8 =>
            s(a, b) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧
              side (same p.1) b = side (same p.1) a ∧ tcl p.1.1.2 p.1.2.2 b = j :=
        filter_congr fun b _ => and_congr_right' (hcb b j)
      have e2 : (univ.filter fun b : Fin 8 => s(a, b) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧
          blab p.1 b = (i, j')) = univ.filter fun b : Fin 8 =>
            s(a, b) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 ∧
              side (same p.1) b = side (same p.1) a ∧ tcl p.1.1.2 p.1.2.2 b = j' :=
        filter_congr fun b _ => and_congr_right' (hcb b j')
      rw [e1, e2]
      have hjz : tcl p.1.1.2 p.1.2.2 a = jz := congrArg Prod.snd hb
      rw [hjz] at hd
      have key : ∀ t j j' : Fin 3, j ≠ t → j' ≠ t → (j = t + 1 ∧ j' = t + 2) ∨
          (j = t + 2 ∧ j' = t + 1) ∨ j = j' := by decide
      rcases key jz j j' hj hj' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
      · exact hd
      · exact hd.symm
      · rfl
  · push Not at hz'
    rw [dg_image_out hz', dg_image_out hz']

end Theta

end BKLOT
