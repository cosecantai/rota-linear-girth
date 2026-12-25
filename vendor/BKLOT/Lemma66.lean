/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Relabel
public import BKLOT.AbsTriImage

/-!
# Lemma 6.6 of Barber–Kühn–Lo–Osthus–Taylor, for triangles: many edge-disjoint absorbers

Let `G` be a tripartite graph with parts of size `n` in which every vertex misses at most `s`
vertices of each other part, and let `H₀, …, H_{m-1}` be tripartite `K₃`-divisible edge sets with
at most `k` vertices each (not necessarily in `G`). The absorbers of Lemma 6.5, relabelled onto
the vertices of the `Hᵢ`, are embedded edge-disjointly into `G` by the greedy embedding of
Lemma 5.2, with the free vertices of each absorber placed in their parts and outside `V(Hᵢ)`.

The embedding is run in `G` augmented by all pairs inside a part: there every set of at most `4`
vertices has at least `n - 4s - 4` common neighbours in each part, and since the absorbers are
tripartite, every embedded edge joins two parts and so lies in `G`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `G` together with all pairs inside a part. -/
def augG (G : SimpleGraph W) (part : W → Fin 3) : SimpleGraph W where
  Adj x y := G.Adj x y ∨ (x ≠ y ∧ part x = part y)
  symm := ⟨fun x y h => h.elim (fun h => Or.inl h.symm) (fun h => Or.inr ⟨h.1.symm, h.2.symm⟩)⟩
  loopless := ⟨fun x h => h.elim (fun h => G.loopless.irrefl x h) (fun h => h.1 rfl)⟩

instance (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3) :
    DecidableRel (augG G part).Adj := fun x y => by
  unfold augG
  infer_instance

/-- **Common neighbourhoods in the augmented graph.** -/
theorem card_common_aug (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3) {n s : ℕ}
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hnon : ∀ x (i : Fin 3), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G.Adj x w) ≤ s)
    (S X : Finset W) (hS : #S ≤ 4) (i : Fin 3) :
    n - 4 * s - 4 - #X ≤
      #(commonNbrs (augG G part) S ∩ ((univ.filter fun w => part w = i) \ X)) := by
  classical
  have hN : #((S.filter fun x => part x ≠ i).biUnion
      fun x => univ.filter fun w => part w = i ∧ ¬ G.Adj x w) ≤ 4 * s := by
    refine card_biUnion_le.trans ?_
    calc ∑ x ∈ S.filter (fun x => part x ≠ i),
          #(univ.filter fun w => part w = i ∧ ¬ G.Adj x w)
        ≤ ∑ x ∈ S.filter (fun x => part x ≠ i), s :=
          sum_le_sum fun x hx => hnon x i (mem_filter.1 hx).2.symm
      _ = #(S.filter fun x => part x ≠ i) * s := by rw [sum_const, smul_eq_mul]
      _ ≤ 4 * s := Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hS)
  have hsub : (univ.filter fun w => part w = i) \ (S ∪ X ∪ (S.filter fun x => part x ≠ i).biUnion
      fun x => univ.filter fun w => part w = i ∧ ¬ G.Adj x w) ⊆
      commonNbrs (augG G part) S ∩ ((univ.filter fun w => part w = i) \ X) := by
    intro w hw
    simp only [mem_sdiff, mem_union, not_or] at hw
    obtain ⟨hwP, ⟨hwS, hwX⟩, hwN⟩ := hw
    refine mem_inter.2 ⟨?_, mem_sdiff.2 ⟨hwP, hwX⟩⟩
    have hwi : part w = i := (mem_filter.1 hwP).2
    simp only [commonNbrs, mem_filter, mem_univ, true_and]
    intro x hx
    by_cases hxi : part x = i
    · exact Or.inr ⟨fun h => hwS (h ▸ hx), hxi.trans hwi.symm⟩
    · by_contra hn
      exact hwN (mem_biUnion.2 ⟨x, mem_filter.2 ⟨hx, hxi⟩,
        mem_filter.2 ⟨mem_univ _, hwi, fun h => hn (Or.inl h)⟩⟩)
  have h1 := card_le_card hsub
  have h2 := le_card_sdiff (S ∪ X ∪ (S.filter fun x => part x ≠ i).biUnion
      fun x => univ.filter fun w => part w = i ∧ ¬ G.Adj x w) (univ.filter fun w => part w = i)
  have h3 := card_union_le (S ∪ X) ((S.filter fun x => part x ≠ i).biUnion
      fun x => univ.filter fun w => part w = i ∧ ¬ G.Adj x w)
  have h4 := card_union_le S X
  have h5 := hpart i
  omega

/-- **One embedded absorber.** If the absorber of `J` is embedded by `f`, with the roots placed
by `r` (injective, class-preserving), the free vertices in their parts and outside the roots, and
every edge mapped to an edge of the augmented graph, then its image lies in `G`, is edge-disjoint
from the image `H` of `J.G`, and both the image and its union with `H` decompose into
triangles. -/
theorem embedded_absorber {G : SimpleGraph W} [DecidableRel G.Adj] {part : W → Fin 3}
    {J : EInput} (hJ : J.Valid) {idx : Sym2 ℕ → ℕ} (hM : J.JH.MValid J.MA idx) {r f : ℕ → W}
    (hr_inj : ∀ u < J.β, ∀ v < J.β, r u = r v → u = v)
    (hr_cls : ∀ u < J.β, part (r u) = J.c u)
    (hroot : ∀ v, v < J.β → f v = r v)
    (hlab : ∀ v ∈ supp (J.absorber idx), J.β ≤ v →
      f v ∈ (univ.filter fun w => part w = J.clsA idx v) \ (range J.β).image r)
    (hinj : ∀ u ∈ supp (J.absorber idx), ∀ v ∈ supp (J.absorber idx), f u = f v → u = v)
    (hedge : ∀ e ∈ J.absorber idx, Sym2.map f e ∈ (augG G part).edgeFinset) :
    (J.absorber idx).image (Sym2.map f) ⊆ G.edgeFinset ∧
      Disjoint ((J.absorber idx).image (Sym2.map f)) (J.G.image (Sym2.map r)) ∧
      HasTriDecomp ((J.absorber idx).image (Sym2.map f)) ∧
      HasTriDecomp ((J.absorber idx).image (Sym2.map f) ∪ J.G.image (Sym2.map r)) := by
  have part_f : ∀ u ∈ supp (J.absorber idx), part (f u) = J.clsA idx u := by
    intro u hu
    by_cases hub : u < J.β
    · rw [hroot u hub, hr_cls u hub, EInput.clsA_lt_β hub]
    · exact (mem_filter.1 (mem_sdiff.1 (hlab u hu (not_lt.1 hub))).1).2
  have key : ∀ x, (∃ e ∈ J.absorber idx ∪ J.G, x ∈ e) → x < J.β ∨ x ∈ supp (J.absorber idx) := by
    rintro x ⟨e, he, hxe⟩
    rcases mem_union.1 he with he | he
    · exact Or.inr (mem_supp.2 ⟨e, he, hxe⟩)
    · exact Or.inl (EInput.G_lt hJ he x hxe)
  have cross : ∀ {u v}, u < J.β → v ∈ supp (J.absorber idx) → J.β ≤ v → f u ≠ f v := by
    intro u v hu hv hbv h
    have := hlab v hv hbv
    rw [← h, hroot u hu] at this
    exact (mem_sdiff.1 this).2 (mem_image.2 ⟨u, mem_range.2 hu, rfl⟩)
  have injU : Set.InjOn f {x | ∃ e ∈ J.absorber idx ∪ J.G, x ∈ e} := by
    intro u hu v hv huv
    rcases lt_or_ge u J.β with hu' | hu' <;> rcases lt_or_ge v J.β with hv' | hv'
    · rw [hroot u hu', hroot v hv'] at huv
      exact hr_inj u hu' v hv' huv
    · exact absurd huv (cross hu' ((key v hv).resolve_left (not_lt.2 hv')) hv')
    · exact absurd huv.symm (cross hv' ((key u hu).resolve_left (not_lt.2 hu')) hu')
    · exact hinj u ((key u hu).resolve_left (not_lt.2 hu')) v
        ((key v hv).resolve_left (not_lt.2 hv')) huv
  have injA : Set.InjOn f {x | ∃ e ∈ J.absorber idx, x ∈ e} :=
    injU.mono fun x hx => by
      obtain ⟨e, he, hx⟩ := hx
      exact ⟨e, mem_union_left _ he, hx⟩
  have imgG : J.G.image (Sym2.map r) = J.G.image (Sym2.map f) := by
    refine image_congr fun e he => ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Sym2.map_mk]
      rw [hroot u (EInput.G_lt hJ he u (Sym2.mem_mk_left _ _)),
        hroot v (EInput.G_lt hJ he v (Sym2.mem_mk_right _ _))]
  refine ⟨fun e' he' => ?_, ?_, (EInput.hasTriDecomp_absorber hJ hM).image injA, ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 he'
    have h := hedge e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at h ⊢
      rcases h with h | ⟨-, h⟩
      · exact h
      · rw [part_f u (mem_supp.2 ⟨_, he, Sym2.mem_mk_left _ _⟩),
          part_f v (mem_supp.2 ⟨_, he, Sym2.mem_mk_right _ _⟩)] at h
        exact absurd h (EInput.cross_absorber hJ hM he)
  · rw [imgG]
    refine disjoint_left.2 fun e' ha hg => ?_
    obtain ⟨a, haA, rfl⟩ := mem_image.1 ha
    obtain ⟨b, hb, hba⟩ := mem_image.1 hg
    have := map_eq_of_injOn injU (mem_union_right _ hb) (mem_union_left _ haA) hba
    subst this
    exact disjoint_left.1 (EInput.disjoint_absorber hJ hM) haA hb
  · rw [imgG, ← image_union]
    exact (EInput.hasTriDecomp_absorber_union hJ hM).image injU

/-- **Lemma 6.6 for triangles.** In a tripartite graph `G` with parts of size `n` in which every
vertex misses at most `s` vertices of each other part, any `m` tripartite `K₃`-divisible edge sets
`Hᵢ` with at most `k` vertices each have edge-disjoint absorbers `Aᵢ ⊆ G`: `Aᵢ` is edge-disjoint
from `Hᵢ` and both `Aᵢ` and `Aᵢ ∪ Hᵢ` decompose into triangles. Moreover every vertex meets at most
`θ + B + m B` edges of the absorbers, where `B = absBound k k²` bounds their numbers of vertices,
provided `n - 4s - 4 - k` exceeds `4 (θ + B + m B) + 2 m B² / θ + B`. -/
theorem exists_absorbers (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    {n s m k θ : ℕ} (w₀ : W)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hnon : ∀ x (i : Fin 3), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G.Adj x w) ≤ s)
    (H : ℕ → Finset (Sym2 W))
    (hloop : ∀ i < m, ∀ e ∈ H i, ¬ e.IsDiag)
    (hcross : ∀ i < m, ∀ x y, s(x, y) ∈ H i → part x ≠ part y)
    (hdiv : ∀ i < m, ∀ x ∈ vset (H i),
      #((vset (H i)).filter fun y => s(x, y) ∈ H i ∧ part y = part x + 1) =
        #((vset (H i)).filter fun y => s(x, y) ∈ H i ∧ part y = part x + 2))
    (hk : ∀ i < m, #(vset (H i)) ≤ k) (hθ : 0 < θ)
    (hroom : 4 * (θ + absBound k (k ^ 2) + m * absBound k (k ^ 2)) +
      2 * m * absBound k (k ^ 2) ^ 2 / θ + absBound k (k ^ 2) < n - 4 * s - 4 - k) :
    ∃ A : ℕ → Finset (Sym2 W),
      (∀ i < m, A i ⊆ G.edgeFinset) ∧ (∀ i < m, Disjoint (A i) (H i)) ∧
      (∀ i < m, HasTriDecomp (A i)) ∧ (∀ i < m, HasTriDecomp (A i ∪ H i)) ∧
      (∀ i < m, ∀ j < m, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ x, edeg ((range m).biUnion A) x ≤ θ + absBound k (k ^ 2) + m * absBound k (k ^ 2) := by
  classical
  have hJ : ∀ i < m, (relabel (H i) w₀ part).Valid := fun i hi =>
    relabel_valid (hloop i hi) (hcross i hi) (hdiv i hi)
  have hex : ∀ i, ∃ idx : Sym2 ℕ → ℕ, i < m →
      (relabel (H i) w₀ part).JH.MValid (relabel (H i) w₀ part).MA idx := by
    intro i
    by_cases hi : i < m
    · obtain ⟨idx, hM⟩ := EInput.exists_JH_idx (hJ i hi)
      exact ⟨idx, fun _ => hM⟩
    · exact ⟨fun _ => 0, fun h => absurd h hi⟩
  choose idx hM using hex
  let g : ℕ → Gadget W := fun i =>
    ⟨(relabel (H i) w₀ part).absorber (idx i), #(vset (H i)), dec (H i) w₀,
      fun v => (univ.filter fun w => part w = (relabel (H i) w₀ part).clsA (idx i) v) \
        (range #(vset (H i))).image (dec (H i) w₀)⟩
  have hX : ∀ i < m, #((range #(vset (H i))).image (dec (H i) w₀)) ≤ k := fun i hi =>
    card_image_le.trans ((card_range _).le.trans (hk i hi))
  have hB : ∀ i < m, #(supp (g i).A) ≤ absBound k (k ^ 2) := by
    intro i hi
    have hsupp : #(supp (relabel (H i) w₀ part).G) ≤ k := by
      rw [supp_relabel]
      exact card_image_le.trans (hk i hi)
    exact (EInput.card_supp_absorber (hJ i hi) (hM i hi)).trans (absBound_mono (hk i hi)
      ((EInput.hA_le _).trans ((card_le_supp_sq _).trans (Nat.pow_le_pow_left hsupp 2))))
  obtain ⟨f, hemb, hdisj, hdeg⟩ := exists_many_embeddings (augG G part) (d := 4)
    (B := absBound k (k ^ 2)) (ρ := m) (m := m) hθ g
    (fun i hi => EInput.natDegen_absorber (hJ i hi) (hM i hi))
    (fun i hi e he => EInput.absorber_loopless (hJ i hi) (hM i hi) he)
    (fun i hi => EInput.touches_absorber (hJ i hi) (hM i hi))
    (fun i hi u _ v _ hu hv h => dec_inj w₀ hu hv h) hB
    (fun x => (card_filter_le _ _).trans (card_range m).le)
    (fun i hi v _ _ S hS => hroom.trans_le ((Nat.sub_le_sub_left (hX i hi) _).trans
      (card_common_aug G part hpart hnon S _ hS _)))
  have emb : ∀ i < m, _ := fun i hi =>
    embedded_absorber (G := G) (hJ i hi) (hM i hi) (r := dec (H i) w₀) (f := f i)
      (fun u hu v hv h => dec_inj w₀ hu hv h) (fun u _ => rfl) (hemb i hi).1 (hemb i hi).2.1
      (hemb i hi).2.2.1 (hemb i hi).2.2.2
  refine ⟨fun i => (g i).A.image (Sym2.map (f i)), fun i hi => (emb i hi).1, fun i hi => ?_,
    fun i hi => (emb i hi).2.2.1, fun i hi => ?_, hdisj, hdeg⟩
  · have := (emb i hi).2.1
    rwa [image_relabel] at this
  · have := (emb i hi).2.2.2
    rwa [image_relabel] at this

end BKLOT
