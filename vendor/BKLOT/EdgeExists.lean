/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.EdgeBalance
public import BKLOT.ThetaEmbed
public import BKLOT.AbsorbersRho

/-!
# An edge balancing graph (Proposition 10.7 of BKLOT, for triangles)

Take `ℓ` edge-disjoint copies `J_s` of `θ(K(N))` in `G` (Lemma 5.2, `exists_theta_copies`), and for
every copy and every *option* (the whole copy, or the copy of `θ(I)` for an irreducible `I`) an
absorber, all edge-disjoint and avoiding the copies, with no edge inside a part (Lemma 6.6,
`exists_absorbers_rho`, in `G` without the copies and without the pairs inside a part). The *unit*
`Q_s` is `J_s` with its absorbers. Then the union `B` of the units is an edge balancing graph:
* it decomposes into triangles, and so does `B` minus the parts `J_s - θ(I_s)` used to balance a
  graph `H` (Proposition 10.6, `hasTriDecomp_sdiff_units`);
* the balanced numbers of edges come from `edge_balance_count`;
* inside the parts only the copies have edges, so `B` is locally balanced (Proposition 10.4(i));
* its maximum degree is bounded by the degree bounds of the two embeddings.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### Generalities -/

theorem card_vset_filter_eq_dg (X : Finset (Sym2 W)) (part : W → Fin 3) (x : W) (j : Fin 3) :
    #((vset X).filter fun y => s(x, y) ∈ X ∧ part y = j) = dg X x (cls part univ j) := by
  unfold dg nbIn cls
  congr 1
  ext y
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨-, h1, h2⟩; exact ⟨h2, h1⟩
  · rintro ⟨h2, h1⟩; exact ⟨vert_mem h1 (Sym2.mem_mk_right _ _), h1, h2⟩

theorem edeg_union_le (A B : Finset (Sym2 W)) (x : W) : edeg (A ∪ B) x ≤ edeg A x + edeg B x := by
  unfold edeg
  rw [filter_union]
  exact card_union_le _ _

theorem edeg_mono {A B : Finset (Sym2 W)} (h : A ⊆ B) (x : W) : edeg A x ≤ edeg B x :=
  card_le_card (filter_subset_filter _ h)

theorem nbIn_union (A B : Finset (Sym2 W)) (x : W) (T : Finset W) :
    nbIn (A ∪ B) x T = nbIn A x T ∪ nbIn B x T := by
  ext y; simp [mem_nbIn, and_or_left]

theorem dg_union {A B : Finset (Sym2 W)} (h : Disjoint A B) (x : W) (T : Finset W) :
    dg (A ∪ B) x T = dg A x T + dg B x T := by
  unfold dg
  rw [nbIn_union, card_union_of_disjoint]
  refine disjoint_left.2 fun y hA hB => disjoint_left.1 h (mem_nbIn.1 hA).2 (mem_nbIn.1 hB).2

theorem dg_biUnion {ι : Type*} [DecidableEq ι] {s : Finset ι} {E : ι → Finset (Sym2 W)}
    (hd : (s : Set ι).PairwiseDisjoint E) (x : W) (T : Finset W) :
    dg (s.biUnion E) x T = ∑ i ∈ s, dg (E i) x T := by
  induction s using Finset.induction_on with
  | empty => simp [dg, nbIn]
  | insert a s ha ih =>
    rw [biUnion_insert, dg_union, ih (hd.subset (by simp)), sum_insert ha]
    rw [disjoint_biUnion_right]
    intro i hi
    exact hd (by simp) (by simp [hi]) (fun h' => ha (h' ▸ hi))

/-- A unit: a core with absorbers, one of which absorbs the core. -/
theorem hasTriDecomp_unit {K : Finset (Sym2 W)} {A : ℕ → Finset (Sym2 W)} {M t₀ : ℕ}
    (ht₀ : t₀ < M) (hA : ∀ t < M, HasTriDecomp (A t))
    (hAd : ∀ t < M, ∀ t' < M, t ≠ t' → Disjoint (A t) (A t'))
    (hKA : ∀ t < M, Disjoint K (A t)) (hK : HasTriDecomp (A t₀ ∪ K)) :
    HasTriDecomp (K ∪ (range M).biUnion A) := by
  classical
  have hset : K ∪ (range M).biUnion A = (A t₀ ∪ K) ∪ ((range M).erase t₀).biUnion A := by
    ext e
    simp only [mem_union, mem_biUnion, mem_range, mem_erase]
    constructor
    · rintro (h | ⟨t, ht, h⟩)
      · exact Or.inl (Or.inr h)
      · by_cases htt : t = t₀
        · subst htt; exact Or.inl (Or.inl h)
        · exact Or.inr ⟨t, ⟨htt, ht⟩, h⟩
    · rintro ((h | h) | ⟨t, ⟨-, ht⟩, h⟩)
      · exact Or.inr ⟨t₀, ht₀, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨t, ht, h⟩
  rw [hset]
  refine HasTriDecomp.union hK (HasTriDecomp.biUnion (fun t ht => hA t
    (mem_range.1 (mem_erase.1 ht).2)) fun t ht t' ht' hne => hAd t
    (mem_range.1 (mem_erase.1 ht).2) t' (mem_range.1 (mem_erase.1 ht').2) hne) ?_
  rw [disjoint_biUnion_right]
  intro t ht
  obtain ⟨htt, ht⟩ := mem_erase.1 ht
  exact disjoint_union_left.2 ⟨hAd t₀ ht₀ t (mem_range.1 ht) (Ne.symm htt),
    hKA t (mem_range.1 ht)⟩

theorem idx_inj {M s s' t t' : ℕ} (ht : t < M) (ht' : t' < M) (h : s * M + t = s' * M + t') :
    s = s' ∧ t = t' := by
  have hM : 0 < M := by omega
  have h1 : (t + s * M) / M = (t' + s' * M) / M := by rw [add_comm t, add_comm t', h]
  rw [Nat.add_mul_div_right _ _ hM, Nat.add_mul_div_right _ _ hM, Nat.div_eq_of_lt ht,
    Nat.div_eq_of_lt ht'] at h1
  simp only [Nat.zero_add] at h1
  subst h1
  exact ⟨rfl, by omega⟩

namespace Theta

variable {k : ℕ}

/-- The irreducible divisible multigraphs on `K₃(k)`. -/
noncomputable def Irr (k : ℕ) : Finset (MG k) := (MG.finite_irreducible (k := k)).toFinset

theorem mem_Irr {I : MG k} : I ∈ Irr k ↔ I.Irreducible := Set.Finite.mem_toFinset _

/-- The options of a unit: the whole copy (`none`), or the copy of `θ(I)`. -/
noncomputable def optL (k : ℕ) : List (Option (MG k)) := none :: (Irr k).toList.map some

/-- The number of options. -/
noncomputable def nOpt (k : ℕ) : ℕ := (optL k).length

theorem optL_zero : (optL k).getD 0 none = none := rfl

theorem nOpt_pos : 0 < nOpt k := by simp [nOpt, optL]

theorem exists_optL {I : MG k} (hI : I ∈ Irr k) : ∃ t < nOpt k, (optL k).getD t none = some I := by
  obtain ⟨t, ht, hI⟩ := List.getElem_of_mem (Finset.mem_toList.2 hI)
  refine ⟨t + 1, ?_, ?_⟩
  · simp only [nOpt, optL, List.length_cons, List.length_map]
    omega
  · rw [optL, List.getD_eq_getElem?_getD, List.getElem?_cons_succ, List.getElem?_map,
      List.getElem?_eq_getElem ht, hI]
    rfl

theorem optL_mem {t : ℕ} (o : Option (MG k)) (h : (optL k).getD t none = o) :
    o = none ∨ ∃ I ∈ Irr k, o = some I := by
  subst h
  cases t with
  | zero => exact Or.inl rfl
  | succ t =>
    simp only [optL, List.getD_cons_succ]
    rw [List.getD_eq_getElem?_getD]
    rcases h : ((Irr k).toList.map some)[t]? with _ | o
    · exact Or.inl rfl
    · simp only [Option.getD_some]
      obtain ⟨hlt, ho⟩ := List.getElem?_eq_some_iff.1 h
      simp only [List.getElem_map] at ho
      exact Or.inr ⟨_, Finset.mem_toList.1 (List.getElem_mem _), ho.symm⟩

/-- The blocks of an option. -/
def optS (N : ℕ) : Option (MG k) → Finset ((KVert k × KVert k) × ℕ)
  | none => bl 0 (Ncst k N)
  | some I => bl 0 I

theorem optS_sub {N : ℕ} (hN : ∀ I : MG k, I.Irreducible → I ≤ Ncst k N) {o : Option (MG k)}
    (ho : o = none ∨ ∃ I ∈ Irr k, o = some I) : optS N o ⊆ bl 0 (Ncst k N) := by
  rcases ho with rfl | ⟨I, hI, rfl⟩
  · exact le_rfl
  · exact bl_mono le_rfl (hN I (mem_Irr.1 hI))

theorem divisible_Ncst (N : ℕ) : (Ncst k N).Divisible := by
  intro v j j' hj hj'
  have h : ∀ j, j ≠ v.2 → (Ncst k N).deg v j = k * N := by
    intro j hj
    unfold MG.deg
    rw [sum_congr rfl fun i _ => (show (Ncst k N).val v (i, j) = N by
      unfold MG.val Ncst
      split_ifs with h1 h2
      · rfl
      · rfl
      · exact absurd (le_antisymm (not_lt.1 h2) (not_lt.1 h1)).symm hj)]
    simp
  rw [h j hj, h j' hj']

theorem divisible_mult_bl {I : MG k} (hI : I.Divisible) : (mult (bl 0 I)).Divisible := by
  intro v j j' hj hj'
  have hI0 : I - 0 = I := funext fun e => Nat.sub_zero _
  have h : ∀ j, (mult (bl 0 I)).deg v j = I.deg v j := fun j => by
    unfold MG.deg
    exact sum_congr rfl fun i _ => by rw [val_mult_bl, hI0]
  rw [h, h]
  exact hI v j j' hj hj'

theorem divisible_optS {N : ℕ} {o : Option (MG k)} (ho : o = none ∨ ∃ I ∈ Irr k, o = some I) :
    (mult (optS N o)).Divisible := by
  rcases ho with rfl | ⟨I, hI, rfl⟩
  · exact divisible_mult_bl (divisible_Ncst N)
  · exact divisible_mult_bl (mem_Irr.1 hI).2.1

/-- The size bound of a copy of `θ(K(N))`. -/
def B₁ (k N : ℕ) : ℕ := 3 * k + 8 * (9 * k ^ 2 * N)

theorem card_supp_le (N : ℕ) : #(supp (Th (bl (k := k) 0 (Ncst k N)))) ≤ B₁ k N :=
  (card_supp_Th _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (card_bl_le N)) _)

/-- `G` without the pairs inside a part. -/
def sepG (G : SimpleGraph W) (P : ℕ → Finset W) (k : ℕ) : SimpleGraph W where
  Adj x y := G.Adj x y ∧ ¬ ∃ i < k, x ∈ P i ∧ y ∈ P i
  symm := ⟨fun x y h => ⟨h.1.symm, fun ⟨i, hi, h1, h2⟩ => h.2 ⟨i, hi, h2, h1⟩⟩⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

theorem cell_disjoint {part : W → Fin 3} {P : ℕ → Finset W}
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i')) :
    ∀ v v' : KVert k, v ≠ v' → Disjoint (cell part P v) (cell part P v') := by
  intro v v' hne
  refine disjoint_left.2 fun w hw hw' => hne ?_
  have h1 := part_of_mem_cls hw
  have h2 := part_of_mem_cls hw'
  have hP : v.1 = v'.1 := by
    by_contra h
    exact disjoint_left.1 (hdisjP v.1 v.1.isLt v'.1 v'.1.isLt (fun h' => h (Fin.ext h')))
      (cls_subset _ _ _ hw) (cls_subset _ _ _ hw')
  exact Prod.ext hP (h1.symm.trans h2)

/-- **Proposition 10.7 for triangles**: an edge balancing graph. -/
theorem exists_edge_balancing (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    (P : ℕ → Finset W) {n N ℓ θ₁ θ₂ σ c₀ cm : ℕ} (w₀ : W)
    (hG3 : ∀ x y, G.Adj x y → part x ≠ part y)
    (hpart : ∀ i, #(univ.filter fun w => part w = i) = n)
    (hcover : ∀ j : Fin 3, cls part univ j = (range k).biUnion fun i => cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hN : ∀ I : MG k, I.Irreducible → I ≤ Ncst k N)
    (hσ : ∀ x (v : KVert k), part x ≠ v.2 → #((cell part P v).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hc₀ : ∀ v : KVert k, c₀ ≤ #(cell part P v)) (hcm : ∀ v : KVert k, #(cell part P v) ≤ cm)
    (hθ₁ : 0 < θ₁) (hθ₂ : 0 < θ₂)
    (hroom₁ : 2 * (θ₁ + B₁ k N + 0 * B₁ k N) + 2 * ℓ * B₁ k N ^ 2 / θ₁ + B₁ k N <
      c₀ - 2 * (σ + 1))
    (hroom₂ : 4 * (θ₂ + absBound (B₁ k N) (B₁ k N ^ 2) +
        nOpt k * (θ₁ + B₁ k N + 0 * B₁ k N) * absBound (B₁ k N) (B₁ k N ^ 2)) +
      2 * (ℓ * nOpt k) * absBound (B₁ k N) (B₁ k N ^ 2) ^ 2 / θ₂ +
        absBound (B₁ k N) (B₁ k N ^ 2) <
      n - 4 * (k * σ + cm + (θ₁ + B₁ k N + 0 * B₁ k N)) - 4 - B₁ k N) :
    ∃ B : Finset (Sym2 W), B ⊆ G.edgeFinset ∧ HasTriDecomp B ∧
      (∀ x, edeg B x ≤ (θ₁ + B₁ k N + 0 * B₁ k N) + (θ₂ + absBound (B₁ k N) (B₁ k N ^ 2) +
        nOpt k * (θ₁ + B₁ k N + 0 * B₁ k N) * absBound (B₁ k N) (B₁ k N ^ 2))) ∧
      (∀ i < k, ∀ x ∈ P i, ∀ j j', j ≠ part x → j' ≠ part x →
        dg B x (cls part (P i) j) = dg B x (cls part (P i) j')) ∧
      ∀ (H : Finset (Sym2 W)) (D : ℕ), Disjoint H B →
        (∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
          dg H v (cls part univ j) = dg H v (cls part univ j')) →
        (∀ (i : Fin k) (v : W) (j j' : Fin 3), j ≠ part v → j' ≠ part v →
          dg H v (cls part (P i) j) ≤ dg H v (cls part (P i) j') + D) →
        9 * k ^ 2 * (3 * (D * cm)) ≤ ℓ →
        ∃ B' ⊆ B, HasTriDecomp (B \ B') ∧ ∃ g : Fin k → Fin k → ℕ,
          ∀ α β : KVert k, α.1 ≠ β.1 → α.2 ≠ β.2 →
            eAB (H ∪ B') (cell part P α) (cell part P β) = g α.1 β.1 := by
  classical
  have hcell := cell_disjoint (part := part) hdisjP
  set S₀ := bl (k := k) 0 (Ncst k N) with hS₀
  have hO : Ord S₀ := ord_bl _ _
  set M := nOpt k with hM
  have hMpos : 0 < M := nOpt_pos
  set B₀ := B₁ k N with hB₀
  -- the copies
  obtain ⟨f, hf, hfG, hfd, hfdeg⟩ := exists_theta_copies G part P hO.ok hθ₁ w₀ (card_supp_le N)
    hσ hc₀ hroom₁
  set J : ℕ → Finset (Sym2 W) := fun s => (Th S₀).image (Sym2.map (f s)) with hJ
  set U := (range ℓ).biUnion J with hU
  -- the graphs to absorb
  set opt : ℕ → Option (MG k) := fun t => (optL k).getD t none with hopt
  have hoptm : ∀ t, opt t = none ∨ ∃ I ∈ Irr k, opt t = some I := fun t => optL_mem _ rfl
  set Hab : ℕ → Finset (Sym2 W) := fun i =>
    (Th (optS N (opt (i % M)))).image (Sym2.map (f (i / M))) with hHab
  have hHabJ : ∀ i, Hab i ⊆ J (i / M) := fun i =>
    image_subset_image (Th_mono (optS_sub hN (hoptm _)))
  have hHabG : ∀ i < ℓ * M, Hab i ⊆ G.edgeFinset := fun i hi =>
    (hHabJ i).trans (hfG _ (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)))
  -- the host graph of the absorbers
  set G' := delEdges (sepG G P k) U with hG'
  have hG'G : ∀ x y, G'.Adj x y → G.Adj x y := fun x y h => h.1.1
  have hnon : ∀ x (i : Fin 3), i ≠ part x →
      #(univ.filter fun w => part w = i ∧ ¬ G'.Adj x w) ≤ k * σ + cm + (θ₁ + B₀ + 0 * B₀) := by
    intro x i hi
    set A1 := (univ : Finset (Fin k)).biUnion fun (a : Fin k) =>
      (cell part P ((a, i) : KVert k)).filter fun w => ¬ G.Adj x w
    set A2 := ((univ : Finset (Fin k)).filter fun (a : Fin k) => x ∈ P a).biUnion
      fun (a : Fin k) => cell part P ((a, i) : KVert k)
    set A3 := univ.filter fun w => s(x, w) ∈ U
    have hsub : (univ.filter fun w => part w = i ∧ ¬ G'.Adj x w) ⊆ A1 ∪ A2 ∪ A3 := by
      intro w hw
      obtain ⟨-, hwi, hw⟩ := mem_filter.1 hw
      have hwcls : w ∈ cls part univ i := by simp [cls, hwi]
      rw [hcover i] at hwcls
      obtain ⟨a, ha, hwa⟩ := mem_biUnion.1 hwcls
      have ha' := mem_range.1 ha
      by_cases hG : G.Adj x w
      · by_cases hsame : ∃ i' < k, x ∈ P i' ∧ w ∈ P i'
        · obtain ⟨i', hi', hx', hw'⟩ := hsame
          have : i' = a := by
            by_contra hne
            exact disjoint_left.1 (hdisjP i' hi' a ha' hne) hw' (cls_subset _ _ _ hwa)
          subst this
          refine mem_union_left _ (mem_union_right _ (mem_biUnion.2 ⟨⟨i', hi'⟩,
            mem_filter.2 ⟨mem_univ _, hx'⟩, hwa⟩))
        · have hU' : s(x, w) ∈ U := by
            by_contra hn
            exact hw ⟨⟨hG, hsame⟩, hn⟩
          exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hU'⟩)
      · exact mem_union_left _ (mem_union_left _ (mem_biUnion.2 ⟨⟨a, ha'⟩, mem_univ _,
          mem_filter.2 ⟨hwa, hG⟩⟩))
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_))
    · refine card_biUnion_le.trans ?_
      calc ∑ a : Fin k, #((cell part P (a, i)).filter fun w => ¬ G.Adj x w)
          ≤ ∑ _a : Fin k, σ := sum_le_sum fun a _ => hσ x (a, i) (Ne.symm hi)
        _ = k * σ := by simp
    · refine card_biUnion_le.trans ?_
      have hle1 : #((univ : Finset (Fin k)).filter fun (a : Fin k) => x ∈ P a) ≤ 1 := by
        refine card_le_one.2 fun a ha b hb => ?_
        by_contra hne
        exact disjoint_left.1 (hdisjP a a.isLt b b.isLt (fun h => hne (Fin.ext h)))
          (mem_filter.1 ha).2 (mem_filter.1 hb).2
      calc ∑ a ∈ (univ : Finset (Fin k)).filter (fun (a : Fin k) => x ∈ P a), #(cell part P ((a, i) : KVert k))
          ≤ ∑ _a ∈ (univ : Finset (Fin k)).filter (fun (a : Fin k) => x ∈ P a), cm :=
            sum_le_sum fun a _ => hcm _
        _ = #((univ : Finset (Fin k)).filter fun (a : Fin k) => x ∈ P a) * cm := by
            rw [sum_const, smul_eq_mul]
        _ ≤ 1 * cm := Nat.mul_le_mul_right _ hle1
        _ = cm := Nat.one_mul _
    · exact (card_nbrs_le_edeg U x).trans (hfdeg x)
  -- the vertices of the graphs to absorb
  have hvsetJ : ∀ s, vset (J s) ⊆ (supp (Th S₀)).image (f s) := by
    intro s x hx
    obtain ⟨e, he, hxe⟩ := mem_vset.1 hx
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    obtain ⟨y, hy, rfl⟩ := Sym2.mem_map.1 hxe
    exact mem_image.2 ⟨y, mem_supp.2 ⟨e', he', hy⟩, rfl⟩
  have hvsetHab : ∀ i, vset (Hab i) ⊆ vset (J (i / M)) :=
    fun i => biUnion_subset_biUnion_of_subset_left _ (hHabJ i)
  have hk : ∀ i < ℓ * M, #(vset (Hab i)) ≤ B₀ := fun i _ =>
    (card_le_card ((hvsetHab i).trans (hvsetJ _))).trans (card_image_le.trans (card_supp_le N))
  have hρ : ∀ x, #((range (ℓ * M)).filter fun i => x ∈ vset (Hab i)) ≤
      M * (θ₁ + B₀ + 0 * B₀) := by
    intro x
    -- the copies through `x`
    have hcopies : #((range ℓ).filter fun s => x ∈ vset (J s)) ≤ θ₁ + B₀ + 0 * B₀ := by
      refine le_trans ?_ (hfdeg x)
      have hex : ∀ s, ∃ e : Sym2 W, s ∈ (range ℓ).filter (fun s => x ∈ vset (J s)) →
          e ∈ J s ∧ x ∈ e := by
        intro s
        by_cases hs : s ∈ (range ℓ).filter (fun s => x ∈ vset (J s))
        · obtain ⟨e, he, hxe⟩ := mem_vset.1 (mem_filter.1 hs).2
          exact ⟨e, fun _ => ⟨he, hxe⟩⟩
        · exact ⟨s(x, x), fun h => absurd h hs⟩
      choose e he using hex
      refine card_le_card_of_injOn e (fun s hs => ?_) (fun s hs s' hs' h => ?_)
      · have hs1 := mem_coe.1 hs
        obtain ⟨h1, h2⟩ := he s hs1
        exact mem_filter.2 ⟨mem_biUnion.2 ⟨s, (mem_filter.1 hs1).1, h1⟩, h2⟩
      · have hs1 := mem_coe.1 hs
        have hs1' := mem_coe.1 hs'
        by_contra hne
        have h2 : e s ∈ J s' := by rw [h]; exact (he s' hs1').1
        exact disjoint_left.1 (hfd s (mem_range.1 (mem_filter.1 hs1).1) s'
          (mem_range.1 (mem_filter.1 hs1').1) hne) (he s hs1).1 h2
    refine (card_le_mul_card_image (f := fun i => i / M) _ M fun s hs => ?_).trans
      (Nat.mul_le_mul_left _ ((card_le_card fun s hs => ?_).trans hcopies))
    · -- a fibre has at most `M` elements
      refine (card_le_card_of_injOn (fun i => i % M) (fun i hi => mem_range.2
        (Nat.mod_lt _ hMpos)) fun i hi i' hi' h => ?_).trans (card_range M).le
      obtain ⟨-, hi⟩ := mem_filter.1 hi
      obtain ⟨-, hi'⟩ := mem_filter.1 hi'
      rw [← Nat.div_add_mod i M, ← Nat.div_add_mod i' M, hi, hi']
      simp only at h
      rw [h]
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hs
      obtain ⟨hi, hx⟩ := mem_filter.1 hi
      exact mem_filter.2 ⟨mem_range.2 (Nat.div_lt_of_lt_mul (by
        rw [Nat.mul_comm]; exact mem_range.1 hi)), hvsetHab i hx⟩
  -- the absorbers
  obtain ⟨A, hAG, hAH, hAd, hAHd, hAdd, hAdeg⟩ := exists_absorbers_rho G' part (n := n)
    (s := k * σ + cm + (θ₁ + B₀ + 0 * B₀)) (m := ℓ * M) (k := B₀) (θ := θ₂)
    (ρ := M * (θ₁ + B₀ + 0 * B₀)) w₀ hpart hnon Hab
    (fun i hi e he => SimpleGraph.not_isDiag_of_mem_edgeFinset (hHabG i hi he))
    (fun i hi x y h => hG3 x y (SimpleGraph.mem_edgeFinset.1 (hHabG i hi h)))
    (fun i hi x _ => by
      rw [card_vset_filter_eq_dg, card_vset_filter_eq_dg]
      have hs : i / M < ℓ := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm] at hi)
      have hf' := hf (i / M) hs
      exact dg_J_cls hO hf' (optS_sub hN (hoptm _)) (divisible_optS (hoptm _)) x _ _
        (by generalize part x = t; revert t; decide)
        (by generalize part x = t; revert t; decide))
    hk hθ₂ hρ hroom₂
  -- indices
  have hdm : ∀ s t, t < M → (s * M + t) / M = s ∧ (s * M + t) % M = t := by
    intro s t ht
    rw [Nat.add_comm (s * M) t]
    refine ⟨?_, ?_⟩
    · rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt ht, Nat.zero_add]
    · rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]
  have hidx : ∀ s < ℓ, ∀ t < M, s * M + t < ℓ * M := by
    intro s hs t ht
    calc s * M + t < s * M + M := by omega
      _ = (s + 1) * M := (Nat.succ_mul s M).symm
      _ ≤ ℓ * M := Nat.mul_le_mul_right _ hs
  have hHabst : ∀ s t, t < M → Hab (s * M + t) = (Th (optS N (opt t))).image (Sym2.map (f s)) := by
    intro s t ht
    simp only [hHab, (hdm s t ht).1, (hdm s t ht).2]
  -- the absorbers avoid the copies and the parts
  have hAU : ∀ i < ℓ * M, Disjoint (A i) U := fun i hi =>
    disjoint_left.2 fun e he heU => (mem_edgeFinset_delEdges (hAG i hi he)).2 heU
  have hAsep : ∀ i < ℓ * M, ∀ x y, s(x, y) ∈ A i → ¬ ∃ a < k, x ∈ P a ∧ y ∈ P a := by
    intro i hi x y h
    have := (mem_edgeFinset_delEdges (hAG i hi h)).1
    exact (SimpleGraph.mem_edgeFinset.1 this).2
  have hJU : ∀ s < ℓ, J s ⊆ U := fun s hs => subset_biUnion_of_mem J (mem_range.2 hs)
  -- the units
  set AA : ℕ → Finset (Sym2 W) := fun s => (range M).biUnion fun t => A (s * M + t) with hAA
  set Q : ℕ → Finset (Sym2 W) := fun s => J s ∪ AA s with hQ
  have hAAd : ∀ s < ℓ, ∀ s' < ℓ, ∀ t < M, ∀ t' < M, (s, t) ≠ (s', t') →
      Disjoint (A (s * M + t)) (A (s' * M + t')) := by
    intro s hs s' hs' t ht t' ht' hne
    refine hAdd _ (hidx s hs t ht) _ (hidx s' hs' t' ht') fun h => hne ?_
    obtain ⟨h1, h2⟩ := idx_inj ht ht' h
    rw [h1, h2]
  have hJAA : ∀ s < ℓ, ∀ s' < ℓ, Disjoint (J s) (AA s') := by
    intro s hs s' hs'
    rw [disjoint_biUnion_right]
    intro t ht
    exact ((hAU _ (hidx s' hs' t (mem_range.1 ht))).mono_right (hJU s hs)).symm
  have hQd : ∀ s < ℓ, ∀ s' < ℓ, s ≠ s' → Disjoint (Q s) (Q s') := by
    intro s hs s' hs' hne
    refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hfd s hs s' hs' hne, hJAA s hs s' hs'⟩,
      disjoint_union_right.2 ⟨(hJAA s' hs' s hs).symm, ?_⟩⟩
    rw [disjoint_biUnion_left]
    intro t ht
    rw [disjoint_biUnion_right]
    intro t' ht'
    exact hAAd s hs s' hs' t (mem_range.1 ht) t' (mem_range.1 ht') fun h => hne (congrArg Prod.fst h)
  have hunit : ∀ s < ℓ, ∀ (K : Finset (Sym2 W)), K ⊆ J s → ∀ t₀ < M,
      HasTriDecomp (A (s * M + t₀) ∪ K) → HasTriDecomp (K ∪ AA s) := by
    intro s hs K hK t₀ ht₀ hdec
    refine hasTriDecomp_unit ht₀ (fun t ht => hAd _ (hidx s hs t ht))
      (fun t ht t' ht' hne => hAAd s hs s hs t ht t' ht' fun h => hne (congrArg Prod.snd h))
      (fun t ht => ((hAU _ (hidx s hs t ht)).mono_right ((hK.trans (hJU s hs)))).symm) hdec
  have hQdec : ∀ s < ℓ, HasTriDecomp (Q s) := by
    intro s hs
    refine hunit s hs (J s) le_rfl 0 hMpos ?_
    have := hAHd _ (hidx s hs 0 hMpos)
    rwa [hHabst s 0 hMpos] at this
  -- the edge balancing graph
  refine ⟨(range ℓ).biUnion Q, ?_, HasTriDecomp.biUnion (fun s hs => hQdec s (mem_range.1 hs))
    (fun s hs s' hs' hne => hQd s (mem_range.1 (mem_coe.1 hs)) s' (mem_range.1 (mem_coe.1 hs'))
      hne), fun x => ?_, ?_, ?_⟩
  · -- inside `G`
    intro e he
    obtain ⟨s, hs, he⟩ := mem_biUnion.1 he
    rcases mem_union.1 he with he | he
    · exact hfG s (mem_range.1 hs) he
    · obtain ⟨t, ht, he⟩ := mem_biUnion.1 he
      have := (mem_edgeFinset_delEdges (hAG _ (hidx s (mem_range.1 hs) t (mem_range.1 ht)) he)).1
      induction e using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.2 (SimpleGraph.mem_edgeFinset.1 this).1
  · -- the maximum degree
    have hsub : (range ℓ).biUnion Q ⊆ U ∪ (range (ℓ * M)).biUnion A := by
      intro e he
      obtain ⟨s, hs, he⟩ := mem_biUnion.1 he
      rcases mem_union.1 he with he | he
      · exact mem_union_left _ (hJU s (mem_range.1 hs) he)
      · obtain ⟨t, ht, he⟩ := mem_biUnion.1 he
        exact mem_union_right _ (mem_biUnion.2 ⟨_, mem_range.2
          (hidx s (mem_range.1 hs) t (mem_range.1 ht)), he⟩)
    exact (edeg_mono hsub x).trans ((edeg_union_le _ _ x).trans
      (Nat.add_le_add (hfdeg x) (hAdeg x)))
  · -- local balance
    intro i hi x hx j j' hj hj'
    have hpd : ((range ℓ : Finset ℕ) : Set ℕ).PairwiseDisjoint Q := fun s hs s' hs' hne =>
      hQd s (mem_range.1 (mem_coe.1 hs)) s' (mem_range.1 (mem_coe.1 hs')) hne
    have hAA0 : ∀ s < ℓ, ∀ jj, dg (AA s) x (cls part (P i) jj) = 0 := by
      intro s hs jj
      refine card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy => ?_)
      obtain ⟨hyT, hxy⟩ := mem_nbIn.1 hy
      obtain ⟨t, ht, hxy⟩ := mem_biUnion.1 hxy
      exact hAsep _ (hidx s hs t (mem_range.1 ht)) x y hxy ⟨i, hi, hx, cls_subset _ _ _ hyT⟩
    have hQJ : ∀ s < ℓ, ∀ jj, dg (Q s) x (cls part (P i) jj) = dg (J s) x (cls part (P i) jj) := by
      intro s hs jj
      rw [dg_union (hJAA s hs s hs), hAA0 s hs jj, Nat.add_zero]
    have hNv : ∀ w u : KVert k, w.2 ≠ u.2 → (mult S₀).val w u = N := by
      intro w u hwu
      rw [val_mult_bl, val_Ncst_sub hwu]
      simp [MG.val]
    have hxc : x ∈ cell part P ((⟨i, hi⟩ : Fin k), part x) := mem_filter.2 ⟨hx, rfl⟩
    rw [dg_biUnion hpd, dg_biUnion hpd]
    refine sum_congr rfl fun s hs => ?_
    rw [hQJ s (mem_range.1 hs), hQJ s (mem_range.1 hs)]
    exact dg_J_cell hO (hf s (mem_range.1 hs)) hcell le_rfl hNv x hxc j j' hj hj'
  · -- edge balancing
    intro H D hHB hdivH hP2 hℓ
    have hHJ : ∀ s < ℓ, Disjoint H (J s) := fun s hs =>
      hHB.mono_right (subset_biUnion_of_mem Q (mem_range.2 hs) |>.trans' subset_union_left)
    obtain ⟨ℓ', hℓ', I, hIrr, g, hg⟩ := edge_balance_count part P hN hcell f hf hfd H hHJ hcover
      hdisjP hdivH hcm hP2 hℓ
    have hIN : ∀ s < ℓ', I s ≤ Ncst k N := fun s hs => hN _ (hIrr s hs)
    set Y : ℕ → Finset (Sym2 W) := fun s => (Th (bl (I s) (Ncst k N))).image (Sym2.map (f s))
      with hY
    set X : ℕ → Finset (Sym2 W) := fun s => (Th (bl 0 (I s))).image (Sym2.map (f s)) with hX
    have hYJ : ∀ s, Y s ⊆ J s := fun s =>
      image_subset_image (Th_mono (bl_mono (fun _ => Nat.zero_le _) le_rfl))
    have hXY : ∀ s < ℓ', J s = X s ∪ Y s ∧ Disjoint (X s) (Y s) := by
      intro s hs
      refine ⟨?_, ?_⟩
      · simp only [hJ, hX, hY, hS₀]
        rw [← image_union, ← Th_union, bl_union (lo := (0 : MG k)) (fun _ => Nat.zero_le _)
          (hIN s hs)]
      · exact disjoint_image_of_injOn (hf s (by omega)).inj
          (Th_mono (bl_mono le_rfl (hIN s hs))) (Th_mono (bl_mono (fun _ => Nat.zero_le _) le_rfl))
          (Th_disjoint bl_disjoint)
    obtain ⟨hsub, hdec⟩ := hasTriDecomp_sdiff_units hℓ' Q Y hQd
      (fun s hs => (hYJ s).trans subset_union_left) hQdec (fun s hs => by
        have hs' : s < ℓ := by omega
        obtain ⟨hJXY, hXYd⟩ := hXY s hs
        have hset : Q s \ Y s = X s ∪ AA s := by
          ext e
          simp only [hQ, mem_sdiff, mem_union]
          constructor
          · rintro ⟨h | h, hY'⟩
            · rw [hJXY] at h
              rcases mem_union.1 h with h | h
              · exact Or.inl h
              · exact absurd h hY'
            · exact Or.inr h
          · rintro (h | h)
            · exact ⟨Or.inl (hJXY ▸ mem_union_left _ h), disjoint_left.1 hXYd h⟩
            · refine ⟨Or.inr h, fun hY' => ?_⟩
              exact disjoint_left.1 (hJAA s hs' s hs') (hYJ s hY') h
        rw [hset]
        obtain ⟨tI, htI, hoI⟩ := exists_optL (mem_Irr.2 (hIrr s hs))
        refine hunit s hs' (X s) (hJXY ▸ subset_union_left) tI htI ?_
        have := hAHd _ (hidx s hs' tI htI)
        rwa [hHabst s tI htI, show opt tI = some (I s) from hoI] at this)
    exact ⟨_, hsub, hdec, g, hg⟩

end Theta

end BKLOT
