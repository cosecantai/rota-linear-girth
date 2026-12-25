/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Reserve81
public import BKLOT.LinkMatch
public import BKLOT.EmbeddingMany
public import BKLOT.StarMatching
public import BKLOT.Partition71

/-!
# The deterministic core of Lemma 8.1 of BKLOT, for triangles

The vertices `B` with many leftover edges after an approximate decomposition are few. Their stars
are covered by triangles `bxy` with `xy` in the reserve `R`: for every `b ∈ B` in turn, a matching
of the reserve (minus the edges already used) between the two halves of the neighbourhood of `b`
covers all but `d` of it, by Hall's theorem with deficiency. The deficiency condition holds because
any two large sets `S, T` of the neighbourhood span at least `d²/4` edges of `G` (density), hence
more reserve edges than were used (robustness of the reserve).
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The edges between two disjoint sets are counted by the degrees. -/
theorem card_eST_eq_sum {X : Finset (Sym2 W)} {S T : Finset W} (hST : Disjoint S T) :
    #(eST X S T) = ∑ x ∈ S, #(T.filter fun y => s(x, y) ∈ X) := by
  classical
  rw [← card_sigma]
  symm
  refine card_bij (fun p _ => s(p.1, p.2)) (fun p hp => ?_) (fun p hp p' hp' h => ?_)
    (fun e he => ?_)
  · obtain ⟨hx, hy⟩ := mem_sigma.1 hp
    obtain ⟨hyT, hxy⟩ := mem_filter.1 hy
    exact mem_filter.2 ⟨hxy, p.1, hx, p.2, hyT, rfl⟩
  · obtain ⟨hx, hy⟩ := mem_sigma.1 hp
    obtain ⟨hx', hy'⟩ := mem_sigma.1 hp'
    rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Sigma.ext h1 (heq_of_eq h2)
    · exact absurd (h1 ▸ (mem_filter.1 hy').1) (disjoint_left.1 hST hx)
  · obtain ⟨he, x, hx, y, hy, rfl⟩ := mem_filter.1 he
    exact ⟨⟨x, y⟩, mem_sigma.2 ⟨hx, mem_filter.2 ⟨hy, he⟩⟩, rfl⟩

/-- **Large sets in a dense bipartite graph span many edges.** If every vertex misses at most `σ`
vertices of the other side, `|Y| ≥ 2σ`, `|X| ≤ |Y| + d/2`, and `S ⊆ X`, `T ⊆ Y` have
`|S| + |T| > |Y| + d`, then `S` and `T` span at least `d²/4` edges. -/
theorem card_eST_large {X Y : Finset W} {G : Finset (Sym2 W)} (hXY : Disjoint X Y) {σ d : ℕ}
    (hX : ∀ x ∈ X, #(Y.filter fun y => s(x, y) ∉ G) ≤ σ)
    (hY : ∀ y ∈ Y, #(X.filter fun x => s(x, y) ∉ G) ≤ σ)
    (hY2 : 2 * σ ≤ #Y) (hXle : 2 * #X ≤ 2 * #Y + d)
    {S T : Finset W} (hS : S ⊆ X) (hT : T ⊆ Y) (hST : #Y + d < #S + #T) :
    d * d ≤ 4 * #(eST G S T) := by
  classical
  have hdisj : Disjoint S T := hXY.mono hS hT
  have hSX := card_le_card hS
  have hTY := card_le_card hT
  -- degrees into `T` and into `S`
  have hdT : ∀ x ∈ S, #T - σ ≤ #(T.filter fun y => s(x, y) ∈ G) := by
    intro x hx
    have h1 := card_filter_add_card_filter_not (s := T) (p := fun y => s(x, y) ∈ G)
    have h2 : #(T.filter fun y => ¬ s(x, y) ∈ G) ≤ σ :=
      (card_le_card (filter_subset_filter _ hT)).trans (hX x (hS hx))
    omega
  have hdS : ∀ y ∈ T, #S - σ ≤ #(S.filter fun x => s(x, y) ∈ G) := by
    intro y hy
    have h1 := card_filter_add_card_filter_not (s := S) (p := fun x => s(x, y) ∈ G)
    have h2 : #(S.filter fun x => ¬ s(x, y) ∈ G) ≤ σ :=
      (card_le_card (filter_subset_filter _ hS)).trans (hY y (hT hy))
    omega
  have heS : #S * (#T - σ) ≤ #(eST G S T) := by
    rw [card_eST_eq_sum hdisj]
    calc #S * (#T - σ) = ∑ _x ∈ S, (#T - σ) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum hdT
  have heT : #T * (#S - σ) ≤ #(eST G S T) := by
    have hsym : eST G S T = eST G T S := by
      ext e; simp only [eST, mem_filter]
      constructor
      · rintro ⟨he, x, hx, y, hy, rfl⟩; exact ⟨he, y, hy, x, hx, Sym2.eq_swap⟩
      · rintro ⟨he, y, hy, x, hx, rfl⟩; exact ⟨he, x, hx, y, hy, Sym2.eq_swap⟩
    rw [hsym, card_eST_eq_sum hdisj.symm]
    calc #T * (#S - σ) = ∑ _y ∈ T, (#S - σ) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun y hy => by
        rw [show (S.filter fun x => s(y, x) ∈ G) = S.filter fun x => s(x, y) ∈ G from
          filter_congr fun x _ => by rw [Sym2.eq_swap]]
        exact hdS y hy
  by_cases hcase : 2 * σ + d ≤ 2 * #T
  · -- every vertex of `S` has at least `d / 2` neighbours in `T`, and `|S| > d`
    have h1 : d ≤ #S := by omega
    have h2 : d ≤ 2 * (#T - σ) := by omega
    calc d * d ≤ #S * (2 * (#T - σ)) := Nat.mul_le_mul h1 h2
      _ = 2 * (#S * (#T - σ)) := by ring
      _ ≤ 2 * #(eST G S T) := Nat.mul_le_mul_left _ heS
      _ ≤ 4 * #(eST G S T) := by omega
  · -- every vertex of `T` has at least `d / 2` neighbours in `S`, and `|T| ≥ d / 2`
    have h1 : d ≤ 2 * #T := by omega
    have h2 : d ≤ 2 * (#S - σ) := by omega
    calc d * d ≤ (2 * #T) * (2 * (#S - σ)) := Nat.mul_le_mul h1 h2
      _ = 4 * (#T * (#S - σ)) := by ring
      _ ≤ 4 * #(eST G S T) := Nat.mul_le_mul_left _ heT

/-- The half of the neighbourhood of `b` in the class `part b + k`, outside `B`. -/
def nbh (part : W → Fin 3) (G : Finset (Sym2 W)) (B : Finset W) (b : W) (k : Fin 3) :
    Finset W :=
  (cl part (part b + k)).filter fun x => s(b, x) ∈ G ∧ x ∉ B

/-- **Covering the stars of the vertices of `B`.** For every `b ∈ B` there is a set `P b` of
neighbours outside `B` with a perfect matching `M b` in the reserve `R`, covering all but `d` of
the half `nbh … b 1` (twice), the matchings being pairwise edge-disjoint. -/
theorem exists_star_cover (part : W → Fin 3) (G R : Finset (Sym2 W)) (B : Finset W) {n σ d : ℕ}
    (hn : ∀ j, #(cl part j) = n)
    (hσ : ∀ x (j : Fin 3), j ≠ part x → #((cl part j).filter fun y => s(x, y) ∉ G) ≤ σ)
    (hY2 : ∀ b ∈ B, 2 * σ ≤ #(nbh part G B b 2))
    (hbal : ∀ b ∈ B, 2 * #(nbh part G B b 1) ≤ 2 * #(nbh part G B b 2) + d)
    (hrob : ∀ (i j : Fin 3) (S T : Finset W), S ⊆ cl part i → T ⊆ cl part j →
      d * d ≤ 4 * #(eST G S T) → #B * n < #(eST R S T)) :
    ∃ P M : W → Finset _, (∀ b ∈ B, P b ⊆ nbh part G B b 1 ∪ nbh part G B b 2 ∧
      IsPM (M b) (P b) ∧ M b ⊆ R ∧ 2 * #(nbh part G B b 1) ≤ #(P b) + 2 * d) ∧
      ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' → Disjoint (M b) (M b') := by
  classical
  have hne12 : ∀ t : Fin 3, t + 1 ≠ t + 2 := by decide
  -- the induction over the subsets of `B`
  suffices h : ∀ B' ⊆ B, ∃ P M : W → Finset _, (∀ b ∈ B', P b ⊆ nbh part G B b 1 ∪
      nbh part G B b 2 ∧ IsPM (M b) (P b) ∧ M b ⊆ R ∧
      2 * #(nbh part G B b 1) ≤ #(P b) + 2 * d) ∧
      ∀ b ∈ B', ∀ b' ∈ B', b ≠ b' → Disjoint (M b) (M b') from h B le_rfl
  intro B' hB'
  induction B' using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅, fun _ => ∅, by simp, by simp⟩
  | insert b B' hb ih =>
    obtain ⟨P, M, hPM, hdisj⟩ := ih ((subset_insert _ _).trans hB')
    have hbB : b ∈ B := hB' (mem_insert_self _ _)
    set X := nbh part G B b 1 with hX
    set Y := nbh part G B b 2 with hY
    set U := B'.biUnion M with hU
    -- the used edges at a vertex
    have hUx : ∀ x, #(U.filter fun e => x ∈ e) ≤ #B := by
      intro x
      have hsub : U.filter (fun e => x ∈ e) ⊆ (B'.filter fun b' => x ∈ P b').biUnion
          fun b' => (M b').filter fun e => x ∈ e := by
        intro e he
        obtain ⟨heU, hxe⟩ := mem_filter.1 he
        obtain ⟨b', hb', he'⟩ := mem_biUnion.1 heU
        obtain ⟨-, hPMb, -, -⟩ := hPM b' hb'
        exact mem_biUnion.2 ⟨b', mem_filter.2 ⟨hb', (hPMb.1 e he').2 x hxe⟩,
          mem_filter.2 ⟨he', hxe⟩⟩
      refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
      calc ∑ b' ∈ B'.filter (fun b' => x ∈ P b'), #((M b').filter fun e => x ∈ e)
          ≤ ∑ _b' ∈ B'.filter (fun b' => x ∈ P b'), 1 := sum_le_sum fun b' hb' => by
            obtain ⟨hb', hx⟩ := mem_filter.1 hb'
            obtain ⟨-, hPMb, -, -⟩ := hPM b' hb'
            obtain ⟨e, ⟨he, hxe⟩, huniq⟩ := hPMb.2 x hx
            refine card_le_one.2 fun e1 he1 e2 he2 => ?_
            rw [huniq e1 ⟨(mem_filter.1 he1).1, (mem_filter.1 he1).2⟩,
              huniq e2 ⟨(mem_filter.1 he2).1, (mem_filter.1 he2).2⟩]
        _ ≤ #B := by
            rw [sum_const, smul_eq_mul, Nat.mul_one]
            exact (card_le_card (filter_subset _ _)).trans
              (card_le_card ((subset_insert _ _).trans hB'))
    -- Hall's condition with deficiency in the reserve minus the used edges
    have hXcl : X ⊆ cl part (part b + 1) := filter_subset _ _
    have hYcl : Y ⊆ cl part (part b + 2) := filter_subset _ _
    have hXY : Disjoint X Y := by
      refine disjoint_left.2 fun x hx hy => hne12 (part b) ?_
      exact (part_of_mem_cls (hXcl hx)).symm.trans (part_of_mem_cls (hYcl hy))
    have hdef : ∀ S ⊆ X, ∀ T ⊆ Y, #Y + d < #S + #T →
        ∃ x ∈ S, ∃ y ∈ T, (s(x, y) ∈ R ∧ s(x, y) ∉ U) := by
      intro S hS T hT hST
      have hlarge := card_eST_large hXY (σ := σ) (d := d)
        (fun x hx => (card_le_card (filter_subset_filter _ hYcl)).trans (hσ x _ (by
          rw [part_of_mem_cls (hXcl hx)]; exact (hne12 (part b)).symm)))
        (fun y hy => (card_le_card (by
          intro x hx
          obtain ⟨hxX, hxy⟩ := mem_filter.1 hx
          exact mem_filter.2 ⟨hXcl hxX, by rwa [Sym2.eq_swap]⟩)).trans (hσ y _ (by
          rw [part_of_mem_cls (hYcl hy)]; exact hne12 (part b))))
        (hY2 b hbB) (hbal b hbB) hS hT hST
      have hR := hrob _ _ S T (hS.trans hXcl) (hT.trans hYcl) hlarge
      -- at most `|S| |B| ≤ n |B|` used edges between `S` and `T`
      have hUST : #(eST U S T) ≤ #B * n := by
        have hsub : eST U S T ⊆ S.biUnion fun x => U.filter fun e => x ∈ e := by
          intro e he
          obtain ⟨heU, x, hx, y, -, rfl⟩ := mem_filter.1 he
          exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨heU, Sym2.mem_mk_left _ _⟩⟩
        refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
        calc ∑ x ∈ S, #(U.filter fun e => x ∈ e) ≤ ∑ _x ∈ S, #B := sum_le_sum fun x _ => hUx x
          _ = #S * #B := by rw [sum_const, smul_eq_mul]
          _ ≤ n * #B := Nat.mul_le_mul_right _ (by
              rw [← hn (part b + 1)]; exact card_le_card (hS.trans hXcl))
          _ = #B * n := Nat.mul_comm _ _
      obtain ⟨e, he, heU⟩ : ∃ e ∈ eST R S T, e ∉ U := by
        by_contra hcon
        push Not at hcon
        have : eST R S T ⊆ eST U S T := fun e he =>
          mem_filter.2 ⟨hcon e he, (mem_filter.1 he).2⟩
        have := card_le_card this
        omega
      obtain ⟨heR, x, hx, y, hy, rfl⟩ := mem_filter.1 he
      exact ⟨x, hx, y, hy, heR, heU⟩
    obtain ⟨X', hX'X, hX'card, f, hf, hfinj⟩ :=
      exists_matching_deficiency (X := X) (Y := Y) (fun x y => s(x, y) ∈ R ∧ s(x, y) ∉ U) d hdef
    -- the new set and matching
    have hfx : ∀ x ∈ X', f x ≠ x := fun x hx h => by
      have := Finset.disjoint_left.1 hXY (hX'X hx)
      exact this (h ▸ (hf x hx).1)
    set Pb := X' ∪ X'.image f with hPb
    set Mb := X'.image fun x => s(x, f x) with hMb
    have hX'img : Disjoint X' (X'.image f) := by
      refine disjoint_left.2 fun x hx hx' => ?_
      obtain ⟨x', hx'', rfl⟩ := mem_image.1 hx'
      exact disjoint_left.1 hXY (hX'X hx) (hf x' hx'').1
    refine ⟨Function.update P b Pb, Function.update M b Mb, fun c hc => ?_,
      fun c hc c' hc' hcc' => ?_⟩
    · by_cases hcb : c = b
      · rw [hcb]
        simp only [Function.update_self]
        refine ⟨union_subset (hX'X.trans subset_union_left) (fun y hy => ?_), ⟨fun e he => ?_,
          fun u hu => ?_⟩, fun e he => ?_, ?_⟩
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
          exact mem_union_right _ (hf x hx).1
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
          refine ⟨by simpa using (hfx x hx).symm, fun v hv => ?_⟩
          rcases Sym2.mem_iff.1 hv with rfl | rfl
          · exact mem_union_left _ hx
          · exact mem_union_right _ (mem_image_of_mem _ hx)
        · rcases mem_union.1 hu with hu | hu
          · refine ⟨s(u, f u), ⟨mem_image_of_mem _ hu, Sym2.mem_mk_left _ _⟩, ?_⟩
            rintro e ⟨he, hue⟩
            obtain ⟨x, hx, rfl⟩ := mem_image.1 he
            rcases Sym2.mem_iff.1 hue with rfl | h
            · rfl
            · exact absurd (h ▸ (hf x hx).1) (disjoint_left.1 hXY (hX'X hu))
          · obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hu
            refine ⟨s(x₀, f x₀), ⟨mem_image_of_mem _ hx₀, Sym2.mem_mk_right _ _⟩, ?_⟩
            rintro e ⟨he, hue⟩
            obtain ⟨x, hx, rfl⟩ := mem_image.1 he
            rcases Sym2.mem_iff.1 hue with h | h
            · exact absurd (h ▸ (hf x₀ hx₀).1) (disjoint_left.1 hXY (hX'X hx))
            · rw [hfinj hx hx₀ h.symm]
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 he
          exact (hf x hx).2.1
        · rw [card_union_of_disjoint hX'img, card_image_of_injOn hfinj, ← hX]
          omega
      · have hcB : c ∈ B' := (mem_insert.1 hc).resolve_left hcb
        simp only [Function.update_of_ne hcb]
        exact hPM c hcB
    · by_cases hcb : c = b <;> by_cases hc'b : c' = b
      · exact absurd (hcb.trans hc'b.symm) hcc'
      · have hc'B : c' ∈ B' := (mem_insert.1 hc').resolve_left hc'b
        rw [hcb, Function.update_self, Function.update_of_ne hc'b]
        refine disjoint_left.2 fun e he he' => ?_
        obtain ⟨x, hx, rfl⟩ := mem_image.1 he
        exact (hf x hx).2.2 (mem_biUnion.2 ⟨c', hc'B, he'⟩)
      · have hcB : c ∈ B' := (mem_insert.1 hc).resolve_left hcb
        rw [hc'b, Function.update_self, Function.update_of_ne hcb]
        refine disjoint_left.2 fun e he' he => ?_
        obtain ⟨x, hx, rfl⟩ := mem_image.1 he
        exact (hf x hx).2.2 (mem_biUnion.2 ⟨c, hcB, he'⟩)
      · have hcB : c ∈ B' := (mem_insert.1 hc).resolve_left hcb
        have hc'B : c' ∈ B' := (mem_insert.1 hc').resolve_left hc'b
        rw [Function.update_of_ne hcb, Function.update_of_ne hc'b]
        exact hdisj c hcB c' hc'B hcc'

end BKLOT
