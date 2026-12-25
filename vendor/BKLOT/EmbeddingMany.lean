/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Embedding

/-!
# Many edge-disjoint labelled embeddings (Lemma 5.2 of Barber–Kühn–Lo–Osthus–Taylor)

The gadgets `g 0, …, g (m-1)` (edge sets on `ℕ` with roots placed in advance and labels for the
free vertices) are embedded one after the other. At each step the edges already used are deleted
from the host graph and the *full* vertices, those already meeting at least `θ` used edges, are
forbidden as images of free vertices. Every vertex then meets at most `θ + B + ρ B` used edges,
where `B` bounds the number of vertices of a gadget and `ρ` the number of gadgets in which a host
vertex is the image of a root.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A gadget: an edge set on `ℕ`, its roots (the vertices below `b`), their placement `f₀`, and
the labels `L` of the free vertices. -/
structure Gadget (V : Type*) where
  /-- The edges. -/
  A : Finset (Sym2 ℕ)
  /-- The vertices below `b` are roots. -/
  b : ℕ
  /-- The placement of the roots. -/
  f₀ : ℕ → V
  /-- The labels of the free vertices. -/
  L : ℕ → Finset V

/-- The host vertices that are images of roots of `g`. -/
def Gadget.rootSet (g : Gadget V) : Finset V := ((supp g.A).filter (· < g.b)).image g.f₀

/-- The number of edges of `H` at `x`. -/
def edeg (H : Finset (Sym2 V)) (x : V) : ℕ := #{e ∈ H | x ∈ e}

/-- `G` with the edges of `H` deleted. -/
def delEdges (G : SimpleGraph V) (H : Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ s(x, y) ∉ H
  symm := ⟨fun x y h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

theorem delEdges_adj {G : SimpleGraph V} {H : Finset (Sym2 V)} {x y : V} :
    (delEdges G H).Adj x y ↔ G.Adj x y ∧ s(x, y) ∉ H := Iff.rfl

instance (G : SimpleGraph V) [DecidableRel G.Adj] (H : Finset (Sym2 V)) :
    DecidableRel (delEdges G H).Adj := fun x y => by
  unfold delEdges
  infer_instance

theorem mem_edgeFinset_delEdges {G : SimpleGraph V} [DecidableRel G.Adj] {H : Finset (Sym2 V)}
    {e : Sym2 V} (he : e ∈ (delEdges G H).edgeFinset) : e ∈ G.edgeFinset ∧ e ∉ H := by
  induction e using Sym2.ind with
  | _ x y =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he ⊢
    exact delEdges_adj.1 he

/-- An edge set on `ℕ` has at most `|supp A|` edges at a vertex. -/
theorem card_edges_at_le (A : Finset (Sym2 ℕ)) (u : ℕ) :
    #{e ∈ A | u ∈ e} ≤ #(supp A) := by
  refine (card_le_card ?_).trans (card_image_le (s := supp A) (f := fun w => s(u, w)))
  intro e he
  obtain ⟨heA, hue⟩ := mem_filter.1 he
  induction e using Sym2.ind with
  | _ x y =>
    rcases Sym2.mem_iff.1 hue with rfl | rfl
    · exact mem_image.2 ⟨y, mem_supp.2 ⟨_, heA, by simp⟩, rfl⟩
    · exact mem_image.2 ⟨x, mem_supp.2 ⟨_, heA, by simp⟩, Sym2.eq_swap⟩

/-- An edge set on `ℕ` has at most `|supp A|²` edges. -/
theorem card_le_supp_sq (A : Finset (Sym2 ℕ)) : #A ≤ #(supp A) ^ 2 := by
  have h : A ⊆ (supp A).sym2 := by
    intro e he
    rw [Finset.mem_sym2_iff]
    intro v hv
    exact mem_supp.2 ⟨e, he, hv⟩
  refine (card_le_card h).trans ?_
  rw [Finset.card_sym2, Nat.choose_two_right]
  apply Nat.div_le_of_le_mul
  rw [Nat.add_sub_cancel]
  rcases Nat.eq_zero_or_pos #(supp A) with h0 | h0
  · simp [h0]
  · nlinarith

/-- The image of a gadget's edges meets a host vertex in at most `|supp A|` edges, when the map is
injective on `supp A`. -/
theorem edeg_image_le (A : Finset (Sym2 ℕ)) (f : ℕ → V)
    (hinj : ∀ u ∈ supp A, ∀ v ∈ supp A, f u = f v → u = v) (x : V) :
    edeg (A.image (Sym2.map f)) x ≤ #(supp A) := by
  classical
  by_cases hx : ∃ u ∈ supp A, f u = x
  · obtain ⟨u, hu, rfl⟩ := hx
    refine (card_le_card ?_).trans ((card_image_le (s := A.filter (u ∈ ·))
      (f := Sym2.map f)).trans (card_edges_at_le A u))
    intro e he
    obtain ⟨he1, hxe⟩ := mem_filter.1 he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he1
    refine mem_image.2 ⟨e', mem_filter.2 ⟨he', ?_⟩, rfl⟩
    obtain ⟨w, hw, hfw⟩ := Sym2.mem_map.1 hxe
    rwa [hinj w (mem_supp.2 ⟨e', he', hw⟩) u hu hfw] at hw
  · push Not at hx
    refine (Nat.eq_zero_of_le_zero ?_).trans_le (Nat.zero_le _)
    refine (card_eq_zero.2 (filter_eq_empty_iff.2 fun e he hxe => ?_)).le
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    obtain ⟨w, hw, hfw⟩ := Sym2.mem_map.1 hxe
    exact hx w (mem_supp.2 ⟨e', he', hw⟩) hfw

/-- Handshake: the edge degrees of a loopless edge set sum to twice its size. -/
theorem sum_edeg (H : Finset (Sym2 V)) (hloop : ∀ e ∈ H, ¬ e.IsDiag) :
    ∑ x, edeg H x = 2 * #H := by
  classical
  simp only [edeg, card_filter]
  rw [sum_comm]
  calc ∑ e ∈ H, ∑ x, (if x ∈ e then 1 else 0) = ∑ e ∈ H, 2 := sum_congr rfl fun e he => by
        rw [← card_filter]
        have : (univ.filter fun x => x ∈ e) = e.toFinset := by
          ext x
          simp [Sym2.mem_toFinset]
        rw [this, Sym2.card_toFinset_of_not_isDiag e (hloop e he)]
    _ = 2 * #H := by rw [sum_const, smul_eq_mul, mul_comm]

/-- The neighbours of `s` along edges of `H` number at most `edeg H s`. -/
theorem card_nbrs_le_edeg (H : Finset (Sym2 V)) (s : V) :
    #(univ.filter fun y => s(s, y) ∈ H) ≤ edeg H s := by
  refine card_le_card_of_injOn (fun y => s(s, y)) (fun y hy => ?_) (fun y _ z _ h => ?_)
  · exact mem_filter.2 ⟨(mem_filter.1 hy).2, Sym2.mem_mk_left _ _⟩
  · exact (Sym2.congr_right.1 h)

/-- A labelled embedding of a gadget. -/
def IsGadgetEmb (G : SimpleGraph V) [DecidableRel G.Adj] (g : Gadget V) (f : ℕ → V) : Prop :=
  (∀ v, v < g.b → f v = g.f₀ v) ∧ (∀ v ∈ supp g.A, g.b ≤ v → f v ∈ g.L v) ∧
    (∀ u ∈ supp g.A, ∀ v ∈ supp g.A, f u = f v → u = v) ∧
    ∀ e ∈ g.A, Sym2.map f e ∈ G.edgeFinset

/-- The edges used by the first `k` gadgets. -/
def usedEdges (g : ℕ → Gadget V) (f : ℕ → ℕ → V) (k : ℕ) : Finset (Sym2 V) :=
  (range k).biUnion fun i => (g i).A.image (Sym2.map (f i))

/-- The number of the first `k` gadgets in which `x` is the image of a root. -/
def rootCount (g : ℕ → Gadget V) (k : ℕ) (x : V) : ℕ := #{i ∈ range k | x ∈ (g i).rootSet}

theorem rootCount_succ (g : ℕ → Gadget V) (k : ℕ) (x : V) :
    rootCount g (k + 1) x = rootCount g k x + if x ∈ (g k).rootSet then 1 else 0 := by
  unfold rootCount
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem many_aux {d B θ ρ m : ℕ} (hθ : 0 < θ) (g : ℕ → Gadget V)
    (hdeg : ∀ i < m, NatDegen d (g i).A) (hloop : ∀ i < m, ∀ e ∈ (g i).A, ¬ e.IsDiag)
    (htouch : ∀ i < m, Touches (g i).b (g i).A)
    (hinj₀ : ∀ i < m, ∀ u ∈ supp (g i).A, ∀ v ∈ supp (g i).A, u < (g i).b → v < (g i).b →
      (g i).f₀ u = (g i).f₀ v → u = v)
    (hB : ∀ i < m, #(supp (g i).A) ≤ B)
    (hρ : ∀ x, rootCount g m x ≤ ρ)
    (hroom : ∀ i < m, ∀ v ∈ supp (g i).A, (g i).b ≤ v → ∀ S : Finset V, S.card ≤ d →
      d * (θ + B + ρ * B) + 2 * m * B ^ 2 / θ + B < #(commonNbrs G S ∩ (g i).L v)) :
    ∀ k ≤ m, ∃ f : ℕ → ℕ → V,
      (∀ i < k, IsGadgetEmb G (g i) (f i)) ∧
      (∀ i < k, ∀ j < k, i < j →
        Disjoint ((g i).A.image (Sym2.map (f i))) ((g j).A.image (Sym2.map (f j)))) ∧
      ∀ x, edeg (usedEdges g f k) x ≤ θ + B + rootCount g k x * B := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun i => (g i).f₀, fun i hi => absurd hi (by omega),
      fun i hi => absurd hi (by omega), fun x => ?_⟩
    simp [usedEdges, edeg]
  | succ k ih =>
    intro hk
    have hkm : k < m := by omega
    obtain ⟨f, hemb, hdisj, hdeg'⟩ := ih (by omega)
    set H := usedEdges g f k with hH
    have hHloop : ∀ e ∈ H, ¬ e.IsDiag := by
      intro e he
      obtain ⟨i, hi, he⟩ := mem_biUnion.1 he
      obtain ⟨e', he', rfl⟩ := mem_image.1 he
      exact G.not_isDiag_of_mem_edgeSet
        (SimpleGraph.mem_edgeFinset.1 ((hemb i (mem_range.1 hi)).2.2.2 e' he'))
    have hHcard : #H ≤ m * B ^ 2 := by
      refine card_biUnion_le.trans ((sum_le_sum fun i hi => (card_image_le.trans
        ((card_le_supp_sq _).trans (Nat.pow_le_pow_left (hB i (by
          have := mem_range.1 hi; omega)) 2)))).trans ?_)
      rw [sum_const, card_range, smul_eq_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    set Full := univ.filter fun x => θ ≤ edeg H x with hFull
    have hFullcard : #Full ≤ 2 * m * B ^ 2 / θ := by
      rw [Nat.le_div_iff_mul_le hθ]
      calc #Full * θ = ∑ x ∈ Full, θ := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ x ∈ Full, edeg H x := sum_le_sum fun x hx => (mem_filter.1 hx).2
        _ ≤ ∑ x, edeg H x := sum_le_sum_of_subset (subset_univ _)
        _ = 2 * #H := sum_edeg H hHloop
        _ ≤ 2 * m * B ^ 2 := by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hHcard
    have hDmax : ∀ s, edeg H s ≤ θ + B + ρ * B := fun s =>
      (hdeg' s).trans (by
        have : rootCount g k s ≤ ρ := (card_le_card (filter_subset_filter _
          (range_subset_range.2 (by omega)))).trans (hρ s)
        have := Nat.mul_le_mul_right B this
        omega)
    obtain ⟨fk, hfb, hfF, hfinj, hfe⟩ := exists_labelled_embedding (delEdges G H)
      (hdeg k hkm) (hloop k hkm) (htouch k hkm) (g k).f₀ (g k).L Full (hinj₀ k hkm)
      (fun v hv hvb S hS => by
        have hsub : (commonNbrs G S ∩ (g k).L v) \ S.biUnion
            (fun s => univ.filter fun y => s(s, y) ∈ H) ⊆
            commonNbrs (delEdges G H) S ∩ (g k).L v := by
          intro w hw
          obtain ⟨hw1, hw2⟩ := mem_sdiff.1 hw
          obtain ⟨hwN, hwL⟩ := mem_inter.1 hw1
          refine mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _, fun s hs => delEdges_adj.2
            ⟨(mem_filter.1 hwN).2 s hs, fun hsw =>
              hw2 (mem_biUnion.2 ⟨s, hs, mem_filter.2 ⟨mem_univ _, hsw⟩⟩)⟩⟩, hwL⟩
        have hbu : #(S.biUnion fun s => univ.filter fun y => s(s, y) ∈ H) ≤
            d * (θ + B + ρ * B) :=
          card_biUnion_le.trans ((sum_le_sum fun s _ =>
            (card_nbrs_le_edeg H s).trans (hDmax s)).trans (by
              rw [sum_const, smul_eq_mul]; exact Nat.mul_le_mul_right _ hS))
        have h1 := card_le_card hsub
        have h2 := le_card_sdiff (S.biUnion fun s => univ.filter fun y => s(s, y) ∈ H)
          (commonNbrs G S ∩ (g k).L v)
        have h3 := hroom k hkm v hv hvb S hS
        have h4 := hB k hkm
        omega)
    refine ⟨Function.update f k fk, fun i hi => ?_, fun i hi j hj hij => ?_, fun x => ?_⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
      · rw [Function.update_of_ne (by omega)]
        exact hemb i hi
      · rw [Function.update_self]
        exact ⟨hfb, fun v hv hvb => (hfF v hv hvb).2, hfinj,
          fun e he => (mem_edgeFinset_delEdges (hfe e he)).1⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
        exact hdisj i (by omega) j hj hij
      · rw [Function.update_of_ne (by omega), Function.update_self]
        refine disjoint_left.2 fun e hei hej => ?_
        obtain ⟨e', he', rfl⟩ := mem_image.1 hej
        exact (mem_edgeFinset_delEdges (hfe e' he')).2
          (mem_biUnion.2 ⟨i, mem_range.2 (by omega), hei⟩)
    · have hU : usedEdges g (Function.update f k fk) (k + 1) =
          H ∪ (g k).A.image (Sym2.map fk) := by
        rw [hH, usedEdges, usedEdges, range_add_one, biUnion_insert, Function.update_self,
          union_comm]
        congr 1
        refine biUnion_congr rfl fun i hi => ?_
        rw [Function.update_of_ne (by have := mem_range.1 hi; omega)]
      have hD : Disjoint H ((g k).A.image (Sym2.map fk)) := by
        refine disjoint_right.2 fun e he heH => ?_
        obtain ⟨e', he', rfl⟩ := mem_image.1 he
        exact (mem_edgeFinset_delEdges (hfe e' he')).2 heH
      have hsplit : edeg (H ∪ (g k).A.image (Sym2.map fk)) x =
          edeg H x + edeg ((g k).A.image (Sym2.map fk)) x := by
        unfold edeg
        rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hD)]
      have hnew := (edeg_image_le (g k).A fk hfinj x).trans (hB k hkm)
      rw [hU, hsplit, rootCount_succ]
      by_cases hroot : x ∈ (g k).rootSet
      · rw [if_pos hroot]
        have := hdeg' x
        nlinarith
      · rw [if_neg hroot, add_zero]
        by_cases h0 : edeg ((g k).A.image (Sym2.map fk)) x = 0
        · rw [h0, add_zero]
          exact hdeg' x
        · obtain ⟨e, he⟩ := card_pos.1 (Nat.pos_of_ne_zero h0)
          obtain ⟨he1, hxe⟩ := mem_filter.1 he
          obtain ⟨e', he', rfl⟩ := mem_image.1 he1
          obtain ⟨w, hw, hfw⟩ := Sym2.mem_map.1 hxe
          have hwA : w ∈ supp (g k).A := mem_supp.2 ⟨e', he', hw⟩
          have hwb : (g k).b ≤ w := by
            by_contra hlt
            push Not at hlt
            refine hroot (mem_image.2 ⟨w, mem_filter.2 ⟨hwA, hlt⟩, ?_⟩)
            rw [← hfb w hlt, hfw]
          have hxF := (hfF w hwA hwb).1
          rw [hfw] at hxF
          have : edeg H x < θ := by
            by_contra hc
            exact hxF (mem_filter.2 ⟨mem_univ _, not_lt.1 hc⟩)
          have := Nat.zero_le (rootCount g k x * B)
          omega

/-- **Lemma 5.2 (many embeddings), operational form.** The gadgets `g 0, …, g (m-1)` embed into
`G`, compatibly with their roots and labels, with pairwise edge-disjoint images, such that every
host vertex meets at most `θ + B + ρ B` of the edges used. -/
theorem exists_many_embeddings {d B θ ρ m : ℕ} (hθ : 0 < θ) (g : ℕ → Gadget V)
    (hdeg : ∀ i < m, NatDegen d (g i).A) (hloop : ∀ i < m, ∀ e ∈ (g i).A, ¬ e.IsDiag)
    (htouch : ∀ i < m, Touches (g i).b (g i).A)
    (hinj₀ : ∀ i < m, ∀ u ∈ supp (g i).A, ∀ v ∈ supp (g i).A, u < (g i).b → v < (g i).b →
      (g i).f₀ u = (g i).f₀ v → u = v)
    (hB : ∀ i < m, #(supp (g i).A) ≤ B)
    (hρ : ∀ x, rootCount g m x ≤ ρ)
    (hroom : ∀ i < m, ∀ v ∈ supp (g i).A, (g i).b ≤ v → ∀ S : Finset V, S.card ≤ d →
      d * (θ + B + ρ * B) + 2 * m * B ^ 2 / θ + B < #(commonNbrs G S ∩ (g i).L v)) :
    ∃ f : ℕ → ℕ → V,
      (∀ i < m, IsGadgetEmb G (g i) (f i)) ∧
      (∀ i < m, ∀ j < m, i ≠ j →
        Disjoint ((g i).A.image (Sym2.map (f i))) ((g j).A.image (Sym2.map (f j)))) ∧
      ∀ x, edeg (usedEdges g f m) x ≤ θ + B + ρ * B := by
  obtain ⟨f, hemb, hdisj, hdeg'⟩ :=
    many_aux G hθ g hdeg hloop htouch hinj₀ hB hρ hroom m le_rfl
  refine ⟨f, hemb, fun i hi j hj hij => ?_, fun x => (hdeg' x).trans (by
    have := Nat.mul_le_mul_right B (hρ x)
    omega)⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact hdisj i hi j hj h
  · exact (hdisj j hj i hi h).symm

end BKLOT
