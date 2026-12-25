/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Core81

/-!
# The assembly of Lemma 8.1 of BKLOT, for triangles (deterministic part)

Let `P` be a packing of edge-disjoint triangles inside `G' ⊆ G - R`, with leftover
`L = G' - ⋃ P`, and let `B` be the vertices with more than `θ` leftover edges. Keep the triangles
of `P` avoiding `B`, and cover the stars of the vertices of `B` by triangles `b x y` with `xy` in
the reserve `R` (`exists_star_cover`). The rest `H` of `G` is covered except:
* at a vertex `v ∉ B`, by its edges in `R`, in `G - R - G'`, in `L` (at most `θ`), and in the
  dropped triangles of `P` (at most two for each vertex of `B`);
* at a vertex `b ∈ B`, by the edges of its star outside the covered part.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The edge degree of a tripartite edge set is the sum of its degrees into the two other
classes. -/
theorem edeg_eq_dcl (part : W → Fin 3) {X : Finset (Sym2 W)}
    (hX : ∀ x y, s(x, y) ∈ X → part x ≠ part y) (v : W) :
    edeg X v = dcl part X v (part v + 1) + dcl part X v (part v + 2) := by
  classical
  have hne12 : ∀ t : Fin 3, t + 1 ≠ t + 2 := by decide
  have hcls : ∀ w, s(v, w) ∈ X → part w = part v + 1 ∨ part w = part v + 2 := by
    intro w h
    have := hX v w h
    generalize part v = t at this ⊢
    generalize part w = u at this ⊢
    revert t u; decide
  unfold dcl
  rw [← card_union_of_disjoint]
  · refine card_bij (fun e he => Sym2.Mem.other (mem_filter.1 he).2) (fun e he => ?_)
      (fun e he e' he' h => ?_) (fun w hw => ?_)
    · obtain ⟨heX, hve⟩ := mem_filter.1 he
      have hmk : s(v, Sym2.Mem.other hve) = e := Sym2.other_spec hve
      have hX' : s(v, Sym2.Mem.other hve) ∈ X := by rw [hmk]; exact heX
      rcases hcls _ hX' with h | h
      · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, hX'⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, hX'⟩)
    · have h1 := Sym2.other_spec (mem_filter.1 he).2
      have h2 := Sym2.other_spec (mem_filter.1 he').2
      rw [← h1, ← h2, h]
    · have hw' : s(v, w) ∈ X := by
        rcases mem_union.1 hw with hw | hw <;> exact (mem_filter.1 hw).2
      refine ⟨s(v, w), mem_filter.2 ⟨hw', Sym2.mem_mk_left _ _⟩, ?_⟩
      have := Sym2.other_spec (Sym2.mem_mk_left v w)
      exact (Sym2.congr_right.1 this)
  · refine disjoint_left.2 fun w h1 h2 => hne12 (part v) ?_
    have a1 := (mem_filter.1 (mem_filter.1 h1).1).2
    have a2 := (mem_filter.1 (mem_filter.1 h2).1).2
    exact a1.symm.trans a2

theorem card_filter_triEdges_le {t : Finset W} (ht : #t = 3) (v : W) :
    #((triEdges t).filter fun e => v ∈ e) ≤ 2 := by
  classical
  by_cases hv : v ∈ t
  · have hsub : (triEdges t).filter (fun e => v ∈ e) ⊆ ((t.erase v).image fun u => s(v, u)) := by
      intro e he
      obtain ⟨het, hve⟩ := mem_filter.1 he
      obtain ⟨hin, hnd⟩ := mem_triEdges.1 het
      refine mem_image.2 ⟨Sym2.Mem.other hve, mem_erase.2 ⟨?_, hin _ (Sym2.other_mem hve)⟩,
        Sym2.other_spec hve⟩
      intro h
      apply hnd
      have := Sym2.other_spec hve
      rw [h] at this
      rw [← this]
      exact Sym2.mk_isDiag_iff.2 rfl
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_erase_of_mem hv, ht]
  · have : (triEdges t).filter (fun e => v ∈ e) = ∅ :=
      filter_eq_empty_iff.2 fun e he hve => hv ((mem_triEdges.1 he).1 v hve)
    rw [this]; exact Nat.zero_le _

/-- **The assembly of Lemma 8.1 (deterministic part).** -/
theorem core81 (part : W → Fin 3) (G R G' : Finset (Sym2 W)) (P : Finset (Finset W))
    (B : Finset W) {n σ d θ : ℕ} (hn : ∀ j, #(cl part j) = n)
    (hRG : R ⊆ G) (hG'G : G' ⊆ G) (hG'R : Disjoint G' R)
    (hP : IsTriDecomp (P.biUnion triEdges) P) (hPG' : P.biUnion triEdges ⊆ G')
    (hB : ∀ v, v ∈ B ↔ θ < edeg (G' \ P.biUnion triEdges) v)
    (hσ : ∀ x (j : Fin 3), j ≠ part x → #((cl part j).filter fun y => s(x, y) ∉ G) ≤ σ)
    (hY2 : ∀ b ∈ B, 2 * σ ≤ #(nbh part G B b 2))
    (hbal : ∀ b ∈ B, 2 * #(nbh part G B b 1) ≤ 2 * #(nbh part G B b 2) + d)
    (hrob : ∀ (i j : Fin 3) (S T : Finset W), S ⊆ cl part i → T ⊆ cl part j →
      d * d ≤ 4 * #(eST G S T) → #B * n < #(eST R S T)) :
    ∃ H ⊆ G, HasTriDecomp (G \ H) ∧
      (∀ v ∉ B, edeg H v ≤ edeg R v + edeg ((G \ R) \ G') v + θ + 2 * #B) ∧
      ∀ b ∈ B, edeg H b + 2 * #(nbh part G B b 1) ≤ edeg G b + 2 * d := by
  classical
  obtain ⟨Pb, M, hPM, hMd⟩ := exists_star_cover part G R B hn hσ hY2 hbal hrob
  set L := G' \ P.biUnion triEdges with hL
  set P1 := P.filter fun t => Disjoint t B with hP1
  set C := B.biUnion fun b => star b (Pb b) ∪ M b with hC
  set Z := P1.biUnion triEdges ∪ C with hZ
  -- the pieces
  have hPbB : ∀ b ∈ B, ∀ x ∈ Pb b, x ∉ B ∧ s(b, x) ∈ G := by
    intro b hb x hx
    rcases mem_union.1 ((hPM b hb).1 hx) with h | h <;>
      exact ⟨(mem_filter.1 h).2.2, (mem_filter.1 h).2.1⟩
  have hMvert : ∀ b ∈ B, ∀ e ∈ M b, ∀ v ∈ e, v ∉ B := fun b hb e he v hv =>
    (hPbB b hb v (((hPM b hb).2.1.1 e he).2 v hv)).1
  have hZG : Z ⊆ G := by
    refine union_subset (fun e he => hG'G (hPG' (biUnion_subset_biUnion_of_subset_left _
      (filter_subset _ _) he))) (biUnion_subset.2 fun b hb => union_subset ?_ ?_)
    · intro e he
      obtain ⟨x, hx, rfl⟩ := mem_star.1 he
      exact (hPbB b hb x hx).2
    · exact (hPM b hb).2.2.1.trans hRG
  refine ⟨G \ Z, sdiff_subset, ?_, fun v hv => ?_, fun b hb => ?_⟩
  · -- the covered part decomposes
    rw [Finset.sdiff_sdiff_eq_self hZG]
    obtain ⟨hP3, hPd, -⟩ := hP
    have hP1d : HasTriDecomp (P1.biUnion triEdges) :=
      ⟨P1, fun t ht => hP3 t (mem_filter.1 ht).1, hPd.subset (filter_subset _ _), rfl⟩
    have hCd : HasTriDecomp C := by
      refine HasTriDecomp.biUnion (fun b hb => hasTriDecomp_star_union
        (fun h => (hPbB b hb b h).1 hb) (hPM b hb).2.1) ?_
      intro b hb b' hb' hne
      simp only [Function.onFun]
      refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, disjoint_union_right.2 ⟨?_, ?_⟩⟩
      · refine disjoint_left.2 fun e he he' => ?_
        obtain ⟨x, hx, rfl⟩ := mem_star.1 he
        obtain ⟨x', hx', hxx'⟩ := mem_star.1 he'
        rcases Sym2.eq_iff.1 hxx' with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hne h1
        · exact (hPbB b' (mem_coe.1 hb') x' hx').1 (h1 ▸ mem_coe.1 hb)
      · refine disjoint_left.2 fun e he he' => ?_
        obtain ⟨x, hx, rfl⟩ := mem_star.1 he
        exact hMvert b' hb' _ he' b (Sym2.mem_mk_left _ _) hb
      · refine disjoint_left.2 fun e he he' => ?_
        obtain ⟨x, hx, rfl⟩ := mem_star.1 he'
        exact hMvert b hb _ he b' (Sym2.mem_mk_left _ _) hb'
      · exact hMd b hb b' hb' hne
    refine hP1d.union hCd ?_
    rw [disjoint_biUnion_right]
    intro b hb
    refine disjoint_union_right.2 ⟨disjoint_left.2 fun e he he' => ?_,
      disjoint_left.2 fun e he he' => ?_⟩
    · obtain ⟨t, ht, het⟩ := mem_biUnion.1 he
      obtain ⟨x, hx, rfl⟩ := mem_star.1 he'
      exact disjoint_left.1 (mem_filter.1 ht).2 ((mem_triEdges.1 het).1 b (Sym2.mem_mk_left _ _))
        hb
    · exact disjoint_left.1 hG'R (hPG' (biUnion_subset_biUnion_of_subset_left _
        (filter_subset _ _) he)) ((hPM b hb).2.2.1 he')
  · -- a vertex outside `B`
    have hvL : edeg L v ≤ θ := by
      by_contra h
      exact hv ((hB v).2 (by omega))
    -- the dropped triangles at `v`
    set Q := P.filter fun t => v ∈ t ∧ ¬ Disjoint t B with hQ
    have hQcard : #Q ≤ #B := by
      have hex : ∀ t ∈ Q, ∃ u ∈ B, u ∈ t := fun t ht => by
        obtain ⟨-, -, h⟩ := mem_filter.1 ht
        obtain ⟨u, hu1, hu2⟩ := not_disjoint_iff.1 h
        exact ⟨u, hu2, hu1⟩
      haveI : Nonempty W := ⟨v⟩
      choose! g hg using hex
      refine card_le_card_of_injOn g (fun t ht => (hg t ht).1) (fun t ht t' ht' h => ?_)
      have ht := mem_coe.1 ht
      have ht' := mem_coe.1 ht'
      by_contra hne
      obtain ⟨htP, hvt, -⟩ := mem_filter.1 ht
      obtain ⟨htP', hvt', -⟩ := mem_filter.1 ht'
      have hu := (hg t ht).2
      have hu' := (hg t' ht').2
      have hvu : v ≠ g t := fun h' => hv (h' ▸ (hg t ht).1)
      have he : s(v, g t) ∈ triEdges t := mem_triEdges.2 ⟨fun w hw => by
        rcases Sym2.mem_iff.1 hw with rfl | rfl <;> assumption, by simpa using hvu⟩
      have he' : s(v, g t) ∈ triEdges t' := mem_triEdges.2 ⟨fun w hw => by
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact hvt'
        · rw [h]; exact hu', by simpa using hvu⟩
      exact disjoint_left.1 (hP.2.1 htP htP' hne) he he'
    have hsub : (G \ Z).filter (fun e => v ∈ e) ⊆ R.filter (fun e => v ∈ e) ∪
        ((G \ R) \ G').filter (fun e => v ∈ e) ∪ L.filter (fun e => v ∈ e) ∪
        Q.biUnion fun t => (triEdges t).filter fun e => v ∈ e := by
      intro e he
      obtain ⟨heGZ, hve⟩ := mem_filter.1 he
      obtain ⟨heG, heZ⟩ := mem_sdiff.1 heGZ
      by_cases heR : e ∈ R
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨heR, hve⟩)))
      by_cases heG' : e ∈ G'
      · by_cases heP : e ∈ P.biUnion triEdges
        · obtain ⟨t, ht, het⟩ := mem_biUnion.1 heP
          refine mem_union_right _ (mem_biUnion.2 ⟨t, mem_filter.2 ⟨ht,
            (mem_triEdges.1 het).1 v hve, fun hdisj => heZ (mem_union_left _
              (mem_biUnion.2 ⟨t, mem_filter.2 ⟨ht, hdisj⟩, het⟩))⟩, mem_filter.2 ⟨het, hve⟩⟩)
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨heG', heP⟩, hve⟩))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.2 ⟨mem_sdiff.2 ⟨mem_sdiff.2 ⟨heG, heR⟩, heG'⟩, hve⟩)))
    have hQe : #(Q.biUnion fun t => (triEdges t).filter fun e => v ∈ e) ≤ 2 * #B := by
      refine card_biUnion_le.trans ?_
      calc ∑ t ∈ Q, #((triEdges t).filter fun e => v ∈ e) ≤ ∑ _t ∈ Q, 2 :=
            sum_le_sum fun t ht => card_filter_triEdges_le (hP.1 t (mem_filter.1 ht).1) v
        _ = 2 * #Q := by rw [sum_const, smul_eq_mul, Nat.mul_comm]
        _ ≤ 2 * #B := Nat.mul_le_mul_left _ hQcard
    have := (card_le_card hsub).trans (card_union_le _ _)
    have h2 := card_union_le (R.filter (fun e => v ∈ e) ∪ ((G \ R) \ G').filter (fun e => v ∈ e))
      (L.filter fun e => v ∈ e)
    have h3 := card_union_le (R.filter (fun e => v ∈ e)) (((G \ R) \ G').filter (fun e => v ∈ e))
    unfold edeg at hvL ⊢
    omega
  · -- a vertex of `B`
    have hstarG : star b (Pb b) ⊆ G := fun e he => by
      obtain ⟨x, hx, rfl⟩ := mem_star.1 he
      exact (hPbB b hb x hx).2
    have hcard_star : #(star b (Pb b)) = #(Pb b) :=
      card_image_of_injective _ fun x y h => Sym2.congr_right.1 h
    have hsub : (G \ Z).filter (fun e => b ∈ e) ∪ star b (Pb b) ⊆ G.filter fun e => b ∈ e := by
      refine union_subset (filter_subset_filter _ sdiff_subset) fun e he => ?_
      obtain ⟨x, hx, rfl⟩ := mem_star.1 he
      exact mem_filter.2 ⟨(hPbB b hb x hx).2, Sym2.mem_mk_left _ _⟩
    have hdisj : Disjoint ((G \ Z).filter fun e => b ∈ e) (star b (Pb b)) :=
      disjoint_left.2 fun e he he' => (mem_sdiff.1 (mem_filter.1 he).1).2
        (mem_union_right _ (mem_biUnion.2 ⟨b, hb, mem_union_left _ he'⟩))
    have h1 := card_le_card hsub
    rw [card_union_of_disjoint hdisj, hcard_star] at h1
    have h2 := (hPM b hb).2.2.2
    unfold edeg
    omega

end BKLOT
