/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegRoute

/-!
# A degree balancing graph (Propositions 10.10 and 10.11 of BKLOT, for triangles)

Embed one copy of `θ(D_{x,z})` for every gadget (all pairs of parts `a < b`, classes `j` and ordered
rook edges `(x, z)` of the cells), and complete the copies to units with absorbers for the whole
copy and for `D₁ - D₂`. The union `B` of the units decomposes into triangles, is locally balanced
(Proposition 10.8(ii)) and has bounded maximum degree. Given a graph `H` satisfying (Q2) and (Q3),
route the imbalances of every cell (Lemma 10.9) and add the parts `D₂` of the gadgets along the
routes: by Proposition 10.8(iii) every vertex of a part `a` then has the same degree into the two
cells of a later part `b` of the classes other than its own, and `B` minus the added parts still
decomposes.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

open Theta

/-- The number of gadgets with a given root, per part. -/
def rookDeg (k cm q : ℕ) : ℕ := k * (2 * (cm / q) + q + 1)

theorem card_vset_image_Th {k : ℕ} (S : Finset ((KVert k × KVert k) × ℕ)) (f : ℕ → W) :
    #(vset ((Th S).image (Sym2.map f))) ≤ #(supp (Th S)) := by
  refine (card_le_card (t := (supp (Th S)).image f) fun x hx => ?_).trans card_image_le
  obtain ⟨e, he, hxe⟩ := mem_vset.1 hx
  obtain ⟨e', he', rfl⟩ := mem_image.1 he
  obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hxe
  exact mem_image.2 ⟨y, mem_supp.2 ⟨e', he', hy⟩, rfl⟩

theorem card_univ_eq (part : W → Fin 3) {n : ℕ}
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n) : Fintype.card W = 3 * n := by
  rw [← card_univ, card_eq_sum_card_fiberwise (f := part) (t := univ) fun _ _ => mem_univ _]
  simp [hpart]

/-- **Propositions 10.10 and 10.11 for triangles**: a degree balancing graph. -/
theorem exists_degree_balancing (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    (P : ℕ → Finset W) {k n q θ₁ θ₂ θr σ c₀ cm D : ℕ} (w₀ : W)
    (hG3 : ∀ x y, G.Adj x y → part x ≠ part y)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hcover : ∀ j : Fin 3, cls part univ j = (range k).biUnion fun i => cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hσ : ∀ x (a : ℕ), a < k → ∀ j : Fin 3, part x ≠ j →
      #((cls part (P a) j).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hc₀ : ∀ a < k, ∀ j : Fin 3, c₀ ≤ #(cls part (P a) j))
    (hcm : ∀ a < k, ∀ j : Fin 3, #(cls part (P a) j) ≤ cm)
    (hq : 0 < q) (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂) (hθr : 0 < θr)
    (hroom₁ : 2 * (θ₁ + BD + 2 * rookDeg k cm q * BD) +
        2 * (3 * n * rookDeg k cm q) * BD ^ 2 / θ₁ + BD < c₀ - 2 * (σ + 1))
    (hroom₂ : 4 * (θ₂ + absBound BD (BD ^ 2) +
        2 * (θ₁ + BD + 2 * rookDeg k cm q * BD) * absBound BD (BD ^ 2)) +
      2 * (3 * n * rookDeg k cm q * 2) * absBound BD (BD ^ 2) ^ 2 / θ₂ +
        absBound BD (BD ^ 2) <
      n - 4 * (k * σ + cm + (θ₁ + BD + 2 * rookDeg k cm q * BD)) - 4 - BD)
    (hroomr : 2 * (θr + 3 + D * 3) + 2 * (cm * D) * 3 ^ 2 / θr + 3 < c₀ / q ^ 2 - 2) :
    ∃ B : Finset (Sym2 W), B ⊆ G.edgeFinset ∧ HasTriDecomp B ∧
      (∀ x, edeg B x ≤ (θ₁ + BD + 2 * rookDeg k cm q * BD) + (θ₂ + absBound BD (BD ^ 2) +
        2 * (θ₁ + BD + 2 * rookDeg k cm q * BD) * absBound BD (BD ^ 2))) ∧
      (∀ i < k, ∀ x ∈ P i, ∀ j j', j ≠ part x → j' ≠ part x →
        dg B x (cls part (P i) j) = dg B x (cls part (P i) j')) ∧
      ∀ H : Finset (Sym2 W), Disjoint H B →
        (∀ a < k, ∀ b < k, a < b → ∀ j c c' : Fin 3, c ≠ j → c' ≠ j →
          eAB H (cls part (P a) j) (cls part (P b) c) =
            eAB H (cls part (P a) j) (cls part (P b) c')) →
        (∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin 3, c ≠ part v → c' ≠ part v →
          dg H v (cls part (P b) c) ≤ dg H v (cls part (P b) c') + D) →
        ∃ B' ⊆ B, HasTriDecomp (B \ B') ∧
          ∀ a < k, ∀ b < k, a < b → ∀ v ∈ P a, ∀ c c' : Fin 3, c ≠ part v → c' ≠ part v →
            dg (H ∪ B') v (cls part (P b) c) = dg (H ∪ B') v (cls part (P b) c') := by
  classical
  set rd := rookDeg k cm q with hrd
  set T := specs part P k q with hT
  set m := #T with hm
  have hmn : m ≤ 3 * n * rd := by
    have := card_specs (part := part) (P := P) hq hdisjP hcm
    rwa [card_univ_eq part hpart] at this
  set t₀ : ℕ × ℕ × Fin 3 × W × W := (0, 0, 0, w₀, w₀)
  set d : ℕ → DSpec W := fun i => toD (tAt T t₀ i) with hd
  have hspec : ∀ i < m, (d i).a < (d i).b ∧ (d i).b < k ∧
      rookAdj (cls part (P (d i).a) (d i).j₁) q (d i).x (d i).y := fun i hi =>
    mem_specs.1 (tAt_mem hi)
  -- the root counts
  have hρ : ∀ w, #((range m).filter fun i => w = (d i).x ∨ w = (d i).y) ≤ 2 * rd := by
    intro w
    show #((range m).filter fun i => w = (tAt T t₀ i).2.2.2.1 ∨ w = (tAt T t₀ i).2.2.2.2) ≤ _
    rw [card_filter_tAt (p := fun t => w = t.2.2.2.1 ∨ w = t.2.2.2.2), filter_or]
    refine (card_union_le _ _).trans ?_
    have h1 : #(T.filter fun t => t.2.2.2.1 = w) ≤ rd :=
      card_specs_x (part := part) (P := P) hq hdisjP hcm w
    have h2 : #(T.filter fun t => t.2.2.2.2 = w) ≤ rd :=
      card_specs_z (part := part) (P := P) hq hdisjP hcm w
    simp only [eq_comm (a := w)]
    omega
  -- the copies of `θ(D)`
  obtain ⟨f, hEmb, hroots, hfG, hfd, hfdeg⟩ := exists_D_copies G part P (S := S₁) ord_S₁.ok
    card_supp_S₁ (m := m) (θ := θ₁) (ρ := 2 * rd) (σ := σ) (c₀ := c₀) hθ₁ d
    (fun i hi => (hspec i hi).2.2.2.2.1)
    (fun i hi => (hspec i hi).2.2.1) (fun i hi => (hspec i hi).2.2.2.1) hρ
    (fun i hi x c j hc hx => by
      have := hspec i hi
      rcases hc with rfl | rfl
      · exact hσ x _ (by omega) j hx
      · exact hσ x _ this.2.1 j hx)
    (fun i hi c j hc => by
      have := hspec i hi
      rcases hc with rfl | rfl
      · exact hc₀ _ (by omega) j
      · exact hc₀ _ this.2.1 j) (by
      have : 2 * m * BD ^ 2 / θ₁ ≤ 2 * (3 * n * rd) * BD ^ 2 / θ₁ :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hmn))
      omega)
  set D₁ : ℕ → Finset (Sym2 W) := fun i => (Th S₁).image (Sym2.map (f i)) with hD₁
  set D₂ : ℕ → Finset (Sym2 W) := fun i => (Th (S₂ (d i).j₁)).image (Sym2.map (f i)) with hD₂
  set D₁₂ : ℕ → Finset (Sym2 W) := fun i =>
    (Th (bl (dMG (d i).j₁) oneMG)).image (Sym2.map (f i)) with hD₁₂
  have hsplit : ∀ i < m, D₁ i = D₂ i ∪ D₁₂ i ∧ Disjoint (D₂ i) (D₁₂ i) := by
    intro i hi
    refine ⟨?_, ?_⟩
    · simp only [hD₁, hD₂, hD₁₂]
      rw [← image_union, ← Th_union, ← S₁_eq]
    · exact disjoint_image_of_injOn (hEmb i hi).inj (Th_mono (S₂_sub _))
        (Th_mono (bl_mono (fun _ => Nat.zero_le _) le_rfl)) (Th_disjoint (S₂_disjoint _))
  have hD₂₁ : ∀ i < m, D₂ i ⊆ D₁ i := fun i hi => (hsplit i hi).1 ▸ subset_union_left
  have hD₁₂₁ : ∀ i < m, D₁₂ i ⊆ D₁ i := fun i hi => (hsplit i hi).1 ▸ subset_union_right
  -- the units
  obtain ⟨Q, hJQ, hQG, hQd, hQdec, hQsep, hQdeg⟩ := exists_units G part P (k := k) (n := n)
    (ℓ := m) (M := 2) (σ := σ) (cm := cm) (Δ := θ₁ + BD + 2 * rd * BD) (Bv := BD) (θ := θ₂) w₀
    hG3 hpart hcover hdisjP hσ hcm D₁ hfG hfd hfdeg (fun i t => if t = 0 then D₁ i else D₁₂ i)
    (by norm_num) (fun s => if_pos rfl)
    (fun s hs t ht => by
      split_ifs
      · exact le_rfl
      · exact hD₁₂₁ s hs)
    (fun s hs t ht => by
      split_ifs
      · exact (card_vset_image_Th _ _).trans card_supp_S₁
      · exact (card_vset_image_Th _ _).trans
          ((card_le_card (supp_mono (Th_mono (bl_mono (fun _ => Nat.zero_le _) le_rfl)))).trans
            card_supp_S₁))
    (fun s hs t ht x j j' hj hj' => by
      split_ifs
      · exact dg_J_cls ord_S₁ (hEmb s hs) le_rfl divisible_S₁ x j j' hj hj'
      · exact dg_J_cls ord_S₁ (hEmb s hs) (bl_mono (fun _ => Nat.zero_le _) le_rfl)
          (divisible_S₁₂ _) x j j' hj hj')
    hθ₂ (by
      have : 2 * (m * 2) * absBound BD (BD ^ 2) ^ 2 / θ₂ ≤
          2 * (3 * n * rd * 2) * absBound BD (BD ^ 2) ^ 2 / θ₂ :=
        Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _
          (Nat.mul_le_mul_right _ hmn)))
      omega)
  have hQdec0 : ∀ s < m, HasTriDecomp (Q s) := fun s hs => by
    have := hQdec s hs 0 (by norm_num) ∅ (empty_subset _) (by simp)
    rwa [sdiff_empty] at this
  have hpdQ : ((range m : Finset ℕ) : Set ℕ).PairwiseDisjoint Q := fun s hs s' hs' hne =>
    hQd s (mem_range.1 (mem_coe.1 hs)) s' (mem_range.1 (mem_coe.1 hs')) hne
  refine ⟨(range m).biUnion Q, fun e he => ?_, HasTriDecomp.biUnion (fun s hs => hQdec0 s
    (mem_range.1 hs)) hpdQ, hQdeg, ?_, ?_⟩
  · obtain ⟨s, hs, he⟩ := mem_biUnion.1 he
    exact hQG s (mem_range.1 hs) he
  · -- local balance
    intro i hi x hx j j' hj hj'
    have hQJ : ∀ s < m, ∀ jj, dg (Q s) x (cls part (P i) jj) = dg (D₁ s) x (cls part (P i) jj) := by
      intro s hs jj
      have hQs : Q s = D₁ s ∪ (Q s \ D₁ s) := (union_sdiff_of_subset (hJQ s hs)).symm
      rw [hQs, dg_union disjoint_sdiff]
      have h0 : dg (Q s \ D₁ s) x (cls part (P i) jj) = 0 := by
        refine card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => ?_)
        obtain ⟨hyT, hxy⟩ := mem_nbIn.1 hy
        obtain ⟨hxyQ, hxyJ⟩ := mem_sdiff.1 hxy
        exact hQsep s hs x y hxyQ hxyJ ⟨i, hi, hx, cls_subset _ _ _ hyT⟩
      rw [h0, Nat.add_zero]
    rw [dg_biUnion hpdQ, dg_biUnion hpdQ]
    refine sum_congr rfl fun s hs => ?_
    have hs := mem_range.1 hs
    rw [hQJ s hs, hQJ s hs]
    obtain ⟨hab, hbk, -⟩ := hspec s hs
    have hdab : Disjoint (P (d s).a) (P (d s).b) := hdisjP _ (by omega) _ hbk (by omega)
    by_cases hi' : i = (d s).a ∨ i = (d s).b
    · exact dg_D₁_local hdab ord_S₁ (fun w u hwu => by
        show (mult (bl 0 oneMG)).val w u = 1
        rw [mult_zero_sub]
        exact oneMG_val w u hwu) (hEmb s hs) hi' x hx j j' hj hj'
    · push Not at hi'
      have hxa : x ∉ P (d s).a := fun h =>
        disjoint_left.1 (hdisjP i hi _ (by omega) hi'.1) hx h
      have hxb : x ∉ P (d s).b := fun h =>
        disjoint_left.1 (hdisjP i hi _ hbk hi'.2) hx h
      rw [dg_D_zero (hEmb s hs) le_rfl x _ (Or.inl ⟨hxa, hxb⟩),
        dg_D_zero (hEmb s hs) le_rfl x _ (Or.inl ⟨hxa, hxb⟩)]
  · -- the balancing property
    intro H hHB hQ2 hQ3
    obtain ⟨E, hE⟩ := exists_routings part P w₀ hq hθr hc₀ hcm hroomr H hQ2 hQ3
    set ABJ : Finset (ℕ × ℕ × Fin 3) := (range k ×ˢ range k ×ˢ (univ : Finset (Fin 3))).filter
      fun p => p.1 < p.2.1 with hABJ
    set Euse : Finset (ℕ × ℕ × Fin 3 × W × W) := ABJ.biUnion fun p =>
      (E p.1 p.2.1 p.2.2).image fun e => (p.1, p.2.1, p.2.2, e.1, e.2) with hEuse
    have hmemE : ∀ t ∈ Euse, ∃ p ∈ ABJ, ∃ e ∈ E p.1 p.2.1 p.2.2,
        t = (p.1, p.2.1, p.2.2, e.1, e.2) := by
      intro t ht
      obtain ⟨p, hp, ht⟩ := mem_biUnion.1 ht
      obtain ⟨e, he, rfl⟩ := mem_image.1 ht
      exact ⟨p, hp, e, he, rfl⟩
    have hABJ' : ∀ p ∈ ABJ, p.1 < k ∧ p.2.1 < k ∧ p.1 < p.2.1 := by
      intro p hp
      obtain ⟨hpm, hpab⟩ := mem_filter.1 hp
      simp only [mem_product, mem_range] at hpm
      exact ⟨hpm.1, hpm.2.1, hpab⟩
    have hEuseT : Euse ⊆ T := by
      intro t ht
      obtain ⟨p, hp, e, he, rfl⟩ := hmemE t ht
      obtain ⟨h1, h2, h3⟩ := hABJ' p hp
      exact mem_specs.2 ⟨h3, h2, (hE p.1 h1 p.2.1 h2 h3 p.2.2).1 e he⟩
    set U := Euse.image (tIdx T) with hU
    have hUm : U ⊆ range m := fun i hi => by
      obtain ⟨t, ht, rfl⟩ := mem_image.1 hi
      exact mem_range.2 (tIdx_lt (hEuseT ht))
    obtain ⟨hsub, hdec⟩ := hasTriDecomp_sdiff_units' U hUm Q D₂ hQd
      (fun s hs => (hD₂₁ s (mem_range.1 (hUm hs))).trans (hJQ s (mem_range.1 (hUm hs))))
      hQdec0 (fun s hs => by
        have hs' := mem_range.1 (hUm hs)
        refine hQdec s hs' 1 (by norm_num) (D₂ s) (hD₂₁ s hs') ?_
        show D₁ s \ D₂ s = D₁₂ s
        rw [(hsplit s hs').1, union_sdiff_left, sdiff_eq_self_of_disjoint (hsplit s hs').2.symm])
    refine ⟨U.biUnion D₂, hsub, hdec, ?_⟩
    intro a ha b hb hab v hv c c' hc hc'
    set j₀ := part v with hj₀
    have hvC : v ∈ cls part (P a) j₀ := mem_filter.2 ⟨hv, rfl⟩
    have hdabP : Disjoint (P a) (P b) := hdisjP a ha b hb (by omega)
    have hpdU : (U : Set ℕ).PairwiseDisjoint D₂ := fun i hi i' hi' hne =>
      (hQd i (mem_range.1 (hUm hi)) i' (mem_range.1 (hUm hi')) hne).mono
        ((hD₂₁ i (mem_range.1 (hUm hi))).trans (hJQ i (mem_range.1 (hUm hi))))
        ((hD₂₁ i' (mem_range.1 (hUm hi'))).trans (hJQ i' (mem_range.1 (hUm hi'))))
    have hHB' : Disjoint H (U.biUnion D₂) := hHB.mono_right hsub
    have hdeg : ∀ cc : Fin 3, dg (H ∪ U.biUnion D₂) v (cls part (P b) cc) =
        dg H v (cls part (P b) cc) + ∑ t ∈ Euse, dg (D₂ (tIdx T t)) v (cls part (P b) cc) := by
      intro cc
      rw [dg_union hHB', dg_biUnion hpdU, hU,
        sum_image fun t ht t' ht' h => tIdx_inj (hEuseT ht) (hEuseT ht') h]
    -- the transfer of every used gadget
    have heq : ∀ t ∈ Euse,
        dg (D₂ (tIdx T t)) v (cls part (P b) c) +
          (if t.1 = a ∧ t.2.1 = b ∧ v = t.2.2.2.1 ∧ c = t.2.2.1 + 1 then 1 else 0) +
          (if t.1 = a ∧ t.2.1 = b ∧ v = t.2.2.2.2 ∧ c' = t.2.2.1 + 1 then 1 else 0) =
        dg (D₂ (tIdx T t)) v (cls part (P b) c') +
          (if t.1 = a ∧ t.2.1 = b ∧ v = t.2.2.2.1 ∧ c' = t.2.2.1 + 1 then 1 else 0) +
          (if t.1 = a ∧ t.2.1 = b ∧ v = t.2.2.2.2 ∧ c = t.2.2.1 + 1 then 1 else 0) := by
      intro t ht
      have htT := hEuseT ht
      set i := tIdx T t with hi
      have him : i < m := tIdx_lt htT
      have hdi : d i = toD t := by simp only [hd, hi]; rw [tAt_tIdx htT]
      have ha' : (d i).a = t.1 := by rw [hdi]; rfl
      have hb' : (d i).b = t.2.1 := by rw [hdi]; rfl
      have hx' : (d i).x = t.2.2.2.1 := by rw [hdi]; rfl
      have hy' : (d i).y = t.2.2.2.2 := by rw [hdi]; rfl
      have hj' : (d i).j₁ = t.2.2.1 := by rw [hdi]; rfl
      obtain ⟨hab₁, hbk₁, -⟩ := hspec i him
      rw [ha', hb'] at hab₁
      rw [hb'] at hbk₁
      by_cases hab' : t.1 = a ∧ t.2.1 = b
      · have hf := hEmb i him
        rw [ha', hb', hab'.1, hab'.2] at hf
        have key := dg_D₂ hdabP hf (S₂_sub (d i).j₁) v hv c c' hc hc'
        rw [(hroots i him).1, (hroots i him).2, hx', hy'] at key
        simp only [hab'.1, hab'.2, true_and]
        rw [← hj']
        exact key
      · have hzero : ∀ cc, dg (D₂ i) v (cls part (P b) cc) = 0 := by
          intro cc
          refine dg_D_zero (hEmb i him) (S₂_sub _) v _ ?_
          rw [ha', hb']
          by_cases hb1 : b = t.2.1
          · have ha1 : t.1 ≠ a := fun h => hab' ⟨h, hb1.symm⟩
            refine Or.inl ⟨fun h => ?_, fun h => ?_⟩
            · exact disjoint_left.1 (hdisjP a ha t.1 (by omega) (Ne.symm ha1)) hv h
            · rw [← hb1] at h
              exact disjoint_left.1 hdabP hv h
          · by_cases hb2 : b = t.1
            · refine Or.inl ⟨fun h => ?_, fun h => ?_⟩
              · rw [← hb2] at h
                exact disjoint_left.1 hdabP hv h
              · exact disjoint_left.1 (hdisjP a ha t.2.1 hbk₁ (by omega)) hv h
            · refine Or.inr fun y hy => ⟨fun h => ?_, fun h => ?_⟩
              · exact disjoint_left.1 (hdisjP b hb t.1 (by omega) hb2) (cls_subset _ _ _ hy) h
              · exact disjoint_left.1 (hdisjP b hb t.2.1 hbk₁ hb1) (cls_subset _ _ _ hy) h
        rw [hzero c, hzero c', if_neg fun h => hab' ⟨h.1, h.2.1⟩,
          if_neg fun h => hab' ⟨h.1, h.2.1⟩, if_neg fun h => hab' ⟨h.1, h.2.1⟩,
          if_neg fun h => hab' ⟨h.1, h.2.1⟩]
    have hs := sum_congr rfl heq
    simp only [sum_add_distrib] at hs
    -- the root counts along the routes
    have hcnt : ∀ (sel : ℕ × ℕ × Fin 3 × W × W → W) (sel' : W × W → W),
        (∀ (p : ℕ × ℕ × Fin 3) (e : W × W), sel (p.1, p.2.1, p.2.2, e.1, e.2) = sel' e) →
        (∀ p ∈ ABJ, ∀ e ∈ E p.1 p.2.1 p.2.2, sel' e ∈ cls part (P p.1) p.2.2) →
        ∀ cc : Fin 3, ∑ t ∈ Euse,
          (if t.1 = a ∧ t.2.1 = b ∧ v = sel t ∧ cc = t.2.2.1 + 1 then 1 else 0) =
            if cc = j₀ + 1 then #((E a b j₀).filter fun e => sel' e = v) else 0 := by
      intro sel sel' hsel hselC cc
      rw [sum_boole]
      split_ifs with hcc
      · symm
        refine card_bij (fun e _ => (a, b, j₀, e.1, e.2)) (fun e he => ?_)
          (fun e he e' he' h => ?_) (fun t ht => ?_)
        · obtain ⟨he, hev⟩ := mem_filter.1 he
          refine mem_filter.2 ⟨mem_biUnion.2 ⟨(a, b, j₀), mem_filter.2 ⟨?_, hab⟩,
            mem_image.2 ⟨e, he, rfl⟩⟩, rfl, rfl, ?_, hcc⟩
          · simp [ha, hb]
          · rw [hsel (a, b, j₀) e, hev]
        · simp only [Prod.mk.injEq] at h
          exact Prod.ext h.2.2.2.1 h.2.2.2.2
        · obtain ⟨ht, h1, h2, h3, -⟩ := mem_filter.1 ht
          obtain ⟨p, hp, e, he, rfl⟩ := hmemE t ht
          simp only at h1 h2 h3
          rw [hsel p e] at h3
          have hC := hselC p hp e he
          have hpj : p.2.2 = j₀ := by
            rw [hj₀, h3]; exact (part_of_mem_cls hC).symm
          refine ⟨e, mem_filter.2 ⟨?_, h3.symm⟩, ?_⟩
          · rw [← h1, ← h2, ← hpj]; exact he
          · rw [h1, h2, hpj]
      · refine card_eq_zero.2 (filter_eq_empty_iff.2 fun t ht h => hcc ?_)
        obtain ⟨h1, h2, h3, h4⟩ := h
        obtain ⟨p, hp, e, he, rfl⟩ := hmemE t ht
        simp only at h1 h2 h3 h4
        rw [hsel p e] at h3
        have hC := hselC p hp e he
        have hpj : p.2.2 = j₀ := by
          rw [hj₀, h3]; exact (part_of_mem_cls hC).symm
        rw [h4, hpj]
    have hselx : ∀ p ∈ ABJ, ∀ e ∈ E p.1 p.2.1 p.2.2, e.1 ∈ cls part (P p.1) p.2.2 :=
      fun p hp e he => by
        obtain ⟨h1, h2, h3⟩ := hABJ' p hp
        exact ((hE p.1 h1 p.2.1 h2 h3 p.2.2).1 e he).1
    have hselz : ∀ p ∈ ABJ, ∀ e ∈ E p.1 p.2.1 p.2.2, e.2 ∈ cls part (P p.1) p.2.2 :=
      fun p hp e he => by
        obtain ⟨h1, h2, h3⟩ := hABJ' p hp
        exact ((hE p.1 h1 p.2.1 h2 h3 p.2.2).1 e he).2.1
    have hcx := hcnt (fun t => t.2.2.2.1) (fun e => e.1) (fun _ _ => rfl) hselx
    have hcz := hcnt (fun t => t.2.2.2.2) (fun e => e.2) (fun _ _ => rfl) hselz
    rw [hcx, hcx, hcz, hcz] at hs
    have hroute := (hE a ha b hb hab j₀).2 v
    have hH := surF_dfcF part P H a b j₀ hvC
    rw [hdeg, hdeg]
    have key : ∀ t j j' : Fin 3, j ≠ t → j' ≠ t → (j = t + 1 ∧ j' = t + 2) ∨
        (j = t + 2 ∧ j' = t + 1) ∨ j = j' := by decide
    have h21 : ∀ t : Fin 3, t + 2 ≠ t + 1 := by decide
    rcases key j₀ c c' hc hc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | rfl
    · simp only [if_true, h21, if_false] at hs
      omega
    · simp only [if_true, h21, if_false] at hs
      omega
    · rfl

end BKLOT
