/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma112Step

/-!
# Lemma 11.2: iterating Lemma 11.1 along the partition sequence

Let `A` be a triangle-decomposable set of edges of `G` crossing the parts of level `1`, avoiding
`R₁`, of small maximum degree (the absorbers). Then all edges of `G - A` except a set `L` of edges
inside the parts of the last level can be decomposed into triangles.
-/

@[expose] public section

open Finset

namespace BKLOT

/-- Degrees of a tripartite edge set with a triangle decomposition are balanced; so is the
difference of two such nested sets. -/
theorem dg_balance_sdiff {W : Type*} [Fintype W] [DecidableEq W] (part : W → Fin 3)
    {X Y : Finset (Sym2 W)} (hYX : Y ⊆ X) (v : W) {j j' : Fin 3}
    (hX : dg X v (cls part univ j) = dg X v (cls part univ j'))
    (hY : dg Y v (cls part univ j) = dg Y v (cls part univ j')) :
    dg (X \ Y) v (cls part univ j) = dg (X \ Y) v (cls part univ j') := by
  have h1 := dg_sdiff_add hYX v (cls part univ j)
  have h2 := dg_sdiff_add hYX v (cls part univ j')
  omega

/-- **Lemma 11.2.** -/
theorem lemma112 {δ : ℝ} (hfrac : FracThresholdLE δ) (hδ : 3 / 4 ≤ δ) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (hδε : δ + ε ≤ 1) {k : ℕ} (hk : 256 / ε ≤ k) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ ε / (2 ^ 40 * k ^ 2)) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ M₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W)
      [DecidableRel G.Adj] (part : W → Fin 3) (n ℓ : ℕ) (α γ : ℝ) (Pt : ℕ → ℕ → Finset W)
      (R : ℕ → Finset (Sym2 W)) (A : Finset (Sym2 W)),
      α ≤ α₀ →
      Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε) (ρ := ρ) (γ := γ) Pt R →
      Pt 0 0 = univ →
      (∀ x y, G.Adj x y → part x ≠ part y) →
      (∀ v (j : Fin 3), j ≠ part v → (δ + ε) * n ≤ #((cls part univ j).filter (G.Adj v))) →
      (∀ q < ℓ, ∀ i < k ^ q, ∀ j, M₀ ≤ #(cls part (Pt q i) j)) →
      A ⊆ G.edgeFinset → (∀ e ∈ A, e ∈ crossE Pt k 1 G.edgeFinset ∧ e ∉ R 1) →
      HasTriDecomp A → (∀ v, (edeg A v : ℝ) ≤ ε / 64 * n / k) →
      ∃ L ⊆ G.edgeFinset \ A, (∀ e ∈ L, ∃ t < k ^ ℓ, ∀ v ∈ e, v ∈ Pt ℓ t) ∧
        HasTriDecomp ((G.edgeFinset \ A) \ L) := by
  obtain ⟨α₀, hα₀, M₀, hstep⟩ := step112 hfrac hδ hε hε4 hδε hk hρ0 hρ
  refine ⟨α₀, hα₀, M₀ + 2 * k, fun W _ _ G _ part n ℓ α γ Pt R A hα h h0 hG3 hdeg hM hAG hAX hAdec
    hAdeg => ?_⟩
  classical
  have hk0 := h.k_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk0
  have hk256 : (256 : ℝ) ≤ k := by
    refine le_trans ?_ hk
    rw [le_div_iff₀ hε]; linarith
  set GE := G.edgeFinset with hGE
  have hA3 : ∀ x y, s(x, y) ∈ A → part x ≠ part y := fun x y hxy =>
    hG3 x y (by have := hAG hxy; rwa [hGE, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at this)
  have hGE3 : ∀ x y, s(x, y) ∈ GE → part x ≠ part y := fun x y hxy =>
    hG3 x y (by rwa [hGE, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hxy)
  have hGbal : ∀ v (j j' : Fin 3), j ≠ part v → j' ≠ part v →
      dg GE v (cls part univ j) = dg GE v (cls part univ j') := by
    intro v j j' hj hj'
    rw [hGE, dg_edgeFinset, dg_edgeFinset]
    exact h.hdiv v j j' hj hj'
  -- the invariant
  have key : ∀ q ≤ ℓ, ∃ L Hq : Finset (Sym2 W),
      (∀ e, e ∈ L ↔ e ∈ GE ∧ (∃ t < k ^ q, ∀ v ∈ e, v ∈ Pt q t) ∧ e ∉ Hq) ∧
      (q < ℓ → ∀ e ∈ Hq, e ∈ crossE Pt k (q + 1) GE ∧ e ∉ R (q + 1)) ∧
      (∀ t < k ^ q, ∀ N, (∀ j, #(cls part (Pt q t) j) = N) → ∀ v ∈ Pt q t,
        (edeg Hq v : ℝ) ≤ ε / 64 * N / k) ∧
      L ⊆ GE \ A ∧ HasTriDecomp ((GE \ A) \ L) := by
    intro q hq
    induction q with
    | zero =>
      refine ⟨GE \ A, A, fun e => ?_, fun _ => hAX, fun t ht N hN v _ => ?_, le_rfl, by
        rw [sdiff_self]; exact hasTriDecomp_empty⟩
      · simp only [mem_sdiff, pow_zero, Nat.lt_one_iff, exists_eq_left, h0, mem_univ,
          implies_true, true_and]
      · have ht0 : t = 0 := by simpa using ht
        subst ht0
        have hNn : N = n := by
          have := hN 0
          rw [h0] at this
          rw [← this, h.hn 0]
        rw [hNn]
        exact hAdeg v
    | succ q ih =>
      obtain ⟨L, Hq, hL, hHq, hHdeg, hLA, hdec⟩ := ih (by omega)
      have hql : q < ℓ := by omega
      -- the balance of `L`
      have hLbal : ∀ v j j', j ≠ part v → j' ≠ part v →
          dg L v (cls part univ j) = dg L v (cls part univ j') := by
        intro v j j' hj hj'
        have h1 := dg_balance_sdiff part hAG v (hGbal v j j' hj hj')
          (dg_cls_univ_of_hasTriDecomp part hAdec hA3 v hj hj')
        have hD3 : ∀ x y, s(x, y) ∈ (GE \ A) \ L → part x ≠ part y := fun x y hxy =>
          hGE3 x y (mem_sdiff.1 (mem_sdiff.1 hxy).1).1
        have h2 := dg_cls_univ_of_hasTriDecomp part hdec hD3 v hj hj'
        have h3 := dg_sdiff_add (sdiff_subset : (GE \ A) \ L ⊆ GE \ A) v (cls part univ j)
        have h4 := dg_sdiff_add (sdiff_subset : (GE \ A) \ L ⊆ GE \ A) v (cls part univ j')
        have h5 : (GE \ A) \ ((GE \ A) \ L) = L := Finset.sdiff_sdiff_eq_self hLA
        rw [h5] at h3 h4
        omega
      -- the class sizes of the parts of level `q`
      have hsz : ∀ i, ∃ N : ℕ, i < k ^ q → ∀ j, #(cls part (Pt q i) j) = N := by
        intro i
        by_cases hi : i < k ^ q
        · obtain ⟨N, hN, -⟩ := h.hsize q hql.le i hi
          exact ⟨N, fun _ => hN⟩
        · exact ⟨0, fun h' => absurd h' hi⟩
      choose Nf hNf using hsz
      -- one step in every part
      have hS : ∀ i, ∃ HS : Finset (Sym2 W), i < k ^ q →
          HS ⊆ insideE (Pt q i) L ∧
          (∀ e ∈ HS, (∃ r < k, ∀ v ∈ e, v ∈ Pt (q + 1) (k * i + r)) ∧
            (q + 1 < ℓ → e ∈ crossE Pt k (q + 2) GE ∧ e ∉ R (q + 2))) ∧
          HasTriDecomp (crossK (fun r => Pt (q + 1) (k * i + r)) k (insideE (Pt q i) L) ∪ HS) ∧
          ∀ v, (edeg HS v : ℝ) ≤ 9 * ρ * Nf i := by
        intro i
        by_cases hi : i < k ^ q
        · obtain ⟨HS, h1, h2, h3, h4⟩ := hstep W G part n ℓ α γ Pt R L Hq q i (Nf i) hα h hG3
            hdeg hql hi (hNf i hi) (by
              have := hM q hql i hi 0
              rw [hNf i hi 0] at this
              omega)
            hL (hHq hql) (fun v hv => hHdeg i hi (Nf i) (hNf i hi) v hv) hLbal
          exact ⟨HS, fun _ => ⟨h1, h2, h3, h4⟩⟩
        · exact ⟨∅, fun h' => absurd h' hi⟩
      choose HSf hHSf using hS
      set Fam : ℕ → Finset (Sym2 W) := fun i =>
        crossK (fun r => Pt (q + 1) (k * i + r)) k (insideE (Pt q i) L) ∪ HSf i with hFam
      set L' := L \ (range (k ^ q)).biUnion Fam with hL'
      set H' := (range (k ^ q)).biUnion HSf with hH'
      -- an edge of `L` lies in a unique part
      have hLpart : ∀ e ∈ L, ∀ i < k ^ q, (∃ v ∈ e, v ∈ Pt q i) → ∀ v ∈ e, v ∈ Pt q i := by
        intro e he i hi ⟨v, hv, hvi⟩
        obtain ⟨-, ⟨t, ht, hall⟩, -⟩ := (hL e).1 he
        have := h.part_unique hql.le ht hi (hall v hv) hvi
        subst this
        exact hall
      have hFamL : ∀ i < k ^ q, Fam i ⊆ L := by
        intro i hi e he
        rcases mem_union.1 he with he | he
        · exact (mem_filter.1 (crossK_subset _ _ _ he)).1
        · exact (mem_filter.1 ((hHSf i hi).1 he)).1
      have hFamIn : ∀ i < k ^ q, ∀ e ∈ Fam i, ∀ v ∈ e, v ∈ Pt q i := by
        intro i hi e he
        rcases mem_union.1 he with he | he
        · exact (mem_filter.1 (crossK_subset _ _ _ he)).2
        · exact (mem_filter.1 ((hHSf i hi).1 he)).2
      have hFamDisj : ((range (k ^ q) : Finset ℕ) : Set ℕ).PairwiseDisjoint Fam := by
        intro a ha b hb hab
        refine disjoint_left.2 fun e h1 h2 => ?_
        induction e using Sym2.ind with
        | _ x y =>
          have hxa := hFamIn a (mem_range.1 ha) _ h1 x (Sym2.mem_mk_left _ _)
          have hxb := hFamIn b (mem_range.1 hb) _ h2 x (Sym2.mem_mk_left _ _)
          exact hab (h.part_unique hql.le (mem_range.1 ha) (mem_range.1 hb) hxa hxb)
      refine ⟨L', H', fun e => ?_, fun hql' e he => ?_, fun t ht N hN v hv => ?_,
        sdiff_subset.trans hLA, ?_⟩
      · -- the characterisation of `L'`
        constructor
        · intro he
          obtain ⟨heL, heF⟩ := mem_sdiff.1 he
          obtain ⟨heG, ⟨i, hi, hall⟩, -⟩ := (hL e).1 heL
          have heE : e ∈ insideE (Pt q i) L := mem_filter.2 ⟨heL, hall⟩
          have hnX : e ∉ crossK (fun r => Pt (q + 1) (k * i + r)) k (insideE (Pt q i) L) :=
            fun hX => heF (mem_biUnion.2 ⟨i, mem_range.2 hi, mem_union_left _ hX⟩)
          have : ∃ r < k, ∀ v ∈ e, v ∈ Pt (q + 1) (k * i + r) := by
            by_contra hcon
            push Not at hcon
            exact hnX (mem_filter.2 ⟨heE, fun r hr hall' => by
              obtain ⟨v, hv, hvn⟩ := hcon r hr
              exact hvn (hall' v hv)⟩)
          obtain ⟨r, hr, hallr⟩ := this
          refine ⟨heG, ⟨k * i + r, h.child_lt hi hr, hallr⟩, fun hH => ?_⟩
          obtain ⟨i', hi', hei'⟩ := mem_biUnion.1 hH
          exact heF (mem_biUnion.2 ⟨i', hi', mem_union_right _ hei'⟩)
        · rintro ⟨heG, ⟨t, ht, hall⟩, heH⟩
          have hk0' := hk0
          have ht' : t / k < k ^ q := by
            rw [Nat.div_lt_iff_lt_mul hk0]
            calc t < k ^ (q + 1) := ht
              _ = k ^ q * k := pow_succ k q
          have hsub := h.hsub q hql (t / k) ht' (t % k) (Nat.mod_lt _ hk0)
          rw [Nat.div_add_mod] at hsub
          have heL : e ∈ L := (hL e).2 ⟨heG, ⟨t / k, ht', fun v hv => hsub (hall v hv)⟩, fun hHq' =>
            (mem_filter.1 (hHq hql e hHq').1).2 t ht hall⟩
          refine mem_sdiff.2 ⟨heL, fun hF => ?_⟩
          obtain ⟨i, hi, hei⟩ := mem_biUnion.1 hF
          have hi := mem_range.1 hi
          rcases mem_union.1 hei with hX | hHS
          · -- `e` lies inside the child `Pt (q+1) t` of `Pt q i`
            obtain ⟨heE, hcr⟩ := mem_filter.1 hX
            induction e using Sym2.ind with
            | _ x y =>
              have hxi := (mem_filter.1 heE).2 x (Sym2.mem_mk_left _ _)
              obtain ⟨r, hr, rfl⟩ := h.child_of_meet hql hi ht hxi (hall x (Sym2.mem_mk_left _ _))
              exact hcr r hr hall
          · exact heH (mem_biUnion.2 ⟨i, mem_range.2 hi, hHS⟩)
      · obtain ⟨i, hi, hei⟩ := mem_biUnion.1 he
        exact ((hHSf i (mem_range.1 hi)).2.1 e hei).2 hql'
      · -- the degrees of `H'`
        have ht' : t / k < k ^ q := by
          rw [Nat.div_lt_iff_lt_mul hk0]
          calc t < k ^ (q + 1) := ht
            _ = k ^ q * k := pow_succ k q
        have hsub := h.hsub q hql (t / k) ht' (t % k) (Nat.mod_lt _ hk0)
        rw [Nat.div_add_mod] at hsub
        have hvi : v ∈ Pt q (t / k) := hsub hv
        have h1 : edeg H' v ≤ edeg (HSf (t / k)) v := by
          unfold edeg
          refine card_le_card fun e he => ?_
          obtain ⟨he1, hve⟩ := mem_filter.1 he
          obtain ⟨i, hi, hei⟩ := mem_biUnion.1 he1
          have hi := mem_range.1 hi
          have hvi' := (mem_filter.1 ((hHSf i hi).1 hei)).2 v hve
          have := h.part_unique hql.le hi ht' hvi' hvi
          subst this
          exact mem_filter.2 ⟨hei, hve⟩
        have h2 := (hHSf (t / k) ht').2.2.2 v
        -- the class size of the child is at least `N_i / k - 1`
        have hchild := h.child_size hql ht' (hNf _ ht') (Nat.mod_lt t hk0) 0
        rw [Nat.div_add_mod, hN 0] at hchild
        have h3 : (Nf (t / k) : ℝ) / k - 1 ≤ N :=
          le_trans (natCast_div_ge _ k hk0) (by exact_mod_cast hchild.1)
        have hNbig : (2 : ℝ) * k ≤ Nf (t / k) := by
          have := hM q hql (t / k) ht' 0
          rw [hNf _ ht' 0] at this
          have : 2 * k ≤ Nf (t / k) := by omega
          exact_mod_cast this
        have h4 : 9 * ρ * (Nf (t / k) : ℝ) ≤ ε / 64 * N / k := by
          have h5 : ρ * (2 ^ 40 * (k : ℝ) ^ 2) ≤ ε := by
            rwa [le_div_iff₀ (by positivity)] at hρ
          have hNf : (Nf (t / k) : ℝ) ≤ 2 * k * N := by
            have h6 : (Nf (t / k) : ℝ) / k - 1 ≤ N := h3
            have h7 : (Nf (t / k) : ℝ) / k ≥ 2 := by rw [ge_iff_le, le_div_iff₀ hkR]; linarith
            have h8 : (Nf (t / k) : ℝ) / k ≤ 2 * N := by linarith
            rw [div_le_iff₀ hkR] at h8
            linarith
          have hρ0' : 0 ≤ ρ := hρ0.le
          have h9 : 9 * ρ * (Nf (t / k) : ℝ) ≤ 9 * ρ * (2 * k * N) :=
            mul_le_mul_of_nonneg_left hNf (by positivity)
          have h10 : ρ * (k : ℝ) ^ 2 * 1152 ≤ ε := by
            have : 0 ≤ ρ * (k : ℝ) ^ 2 := by positivity
            linarith
          have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
          have h11 : (N : ℝ) / (64 * k) * (ρ * (k : ℝ) ^ 2 * 1152) ≤ (N : ℝ) / (64 * k) * ε :=
            mul_le_mul_of_nonneg_left h10 (by positivity)
          have e1 : (N : ℝ) / (64 * k) * (ρ * (k : ℝ) ^ 2 * 1152) = 9 * ρ * (2 * k * N) := by
            field_simp; ring
          have e2 : (N : ℝ) / (64 * k) * ε = ε / 64 * N / k := by field_simp
          linarith
        have : (edeg H' v : ℝ) ≤ edeg (HSf (t / k)) v := by exact_mod_cast h1
        linarith
      · -- the decomposition
        have heq : (GE \ A) \ L' = (GE \ A) \ L ∪ (range (k ^ q)).biUnion Fam := by
          ext e
          simp only [mem_sdiff, mem_union, hL']
          constructor
          · rintro ⟨hGA, hn⟩
            by_cases heL : e ∈ L
            · right
              by_contra hF
              exact hn ⟨heL, hF⟩
            · exact Or.inl ⟨hGA, heL⟩
          · rintro (⟨hGA, heL⟩ | hF)
            · exact ⟨hGA, fun ⟨h', _⟩ => heL h'⟩
            · obtain ⟨i, hi, hei⟩ := mem_biUnion.1 hF
              have heL := hFamL i (mem_range.1 hi) hei
              exact ⟨mem_sdiff.1 (hLA heL), fun ⟨_, h'⟩ => h' hF⟩
        rw [heq]
        refine hdec.union (HasTriDecomp.biUnion (fun i hi => (hHSf i (mem_range.1 hi)).2.2.1)
          hFamDisj) ?_
        refine disjoint_left.2 fun e h1 h2 => ?_
        obtain ⟨i, hi, hei⟩ := mem_biUnion.1 h2
        exact (mem_sdiff.1 h1).2 (hFamL i (mem_range.1 hi) hei)
  obtain ⟨L, Hq, hL, -, -, hLA, hdec⟩ := key ℓ le_rfl
  exact ⟨L, hLA, fun e he => ((hL e).1 he).2.1, hdec⟩

end BKLOT
