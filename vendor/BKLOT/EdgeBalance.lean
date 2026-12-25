/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ThetaHost
public import BKLOT.AbsTri

/-!
# Edge balancing (Propositions 10.5 and 10.6 of BKLOT, for triangles): the counting

Let `J_0, …, J_{ℓ-1}` be edge-disjoint copies of `θ(K(N))` in the host, where `N` bounds the
multiplicities of the irreducible divisible multigraphs on `K₃(k)`. Let `H` be a `K₃`-divisible
graph, edge-disjoint from the copies, whose excess multigraph decomposes into `ℓ' ≤ ℓ` irreducible
multigraphs `I_0, …, I_{ℓ'-1}` (Proposition 10.3). Adding to `H`, for each `s < ℓ'`, the part
`J_s - θ(I_s)` of the copy `J_s` (the blocks with `I_s e ≤ c < N`) makes the number of edges between
two cells in different parts and classes depend only on the two parts: by Proposition 10.4(ii) it is
`p(i₁, i₂) + ∑_s (e_{K(N) - I_s}(W^{i₁}, W^{i₂}) + N)`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W] {k : ℕ}

theorem MG.val_add (m m' : MG k) (v u : KVert k) : (m + m').val v u = m.val v u + m'.val v u := by
  unfold MG.val; split_ifs <;> simp

theorem MG.val_sum (I : ℕ → MG k) (n : ℕ) (v u : KVert k) :
    (∑ s ∈ range n, I s).val v u = ∑ s ∈ range n, (I s).val v u := by
  induction n with
  | zero => simp [MG.val]
  | succ n ih => rw [sum_range_succ, sum_range_succ, MG.val_add, ih]

theorem MG.sum_range_getD (L : List (MG k)) : ∑ s ∈ range L.length, L.getD s 0 = L.sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons, sum_range_succ', List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero, ih]
    exact add_comm _ _

theorem eAB_union {X Y : Finset (Sym2 W)} (h : Disjoint X Y) (A B : Finset W) :
    eAB (X ∪ Y) A B = eAB X A B + eAB Y A B := by
  unfold eAB
  rw [← card_union_of_disjoint (disjoint_filter.2 fun p _ h1 h2 => disjoint_left.1 h h1 h2),
    ← filter_or]
  congr 1
  ext p
  simp [mem_union]

theorem eAB_biUnion {ι : Type*} [DecidableEq ι] {s : Finset ι} {X : ι → Finset (Sym2 W)}
    (hd : (s : Set ι).PairwiseDisjoint X) (A B : Finset W) :
    eAB (s.biUnion X) A B = ∑ i ∈ s, eAB (X i) A B := by
  induction s using Finset.induction_on with
  | empty => simp [eAB]
  | insert a s ha ih =>
    rw [biUnion_insert, eAB_union, ih (hd.subset (by simp)), sum_insert ha]
    rw [disjoint_biUnion_right]
    intro i hi
    exact hd (by simp) (by simp [hi]) (fun h' => ha (h' ▸ hi))

/-- The excess multiplicity plus the minimum is the number of edges. -/
theorem eAB_eq_excess (part : W → Fin 3) (P : ℕ → Finset W) (H : Finset (Sym2 W))
    {α β : KVert k} (hc : α.2 ≠ β.2) :
    eAB H (cell part P α) (cell part P β) =
      (excess part P k H).val α β + pmin part P H α.1 β.1 := by
  rw [excess_val part P H hc]
  have := pmin_le part P H α.1 β.1 hc
  unfold cell
  omega

/-- Images of disjoint edge sets under a map injective on the support are disjoint. -/
theorem disjoint_image_of_injOn {A B C : Finset (Sym2 ℕ)} {f : ℕ → W}
    (hinj : ∀ x ∈ supp C, ∀ y ∈ supp C, f x = f y → x = y) (hA : A ⊆ C) (hB : B ⊆ C)
    (h : Disjoint A B) : Disjoint (A.image (Sym2.map f)) (B.image (Sym2.map f)) := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨a, ha, rfl⟩ := mem_image.1 hz
  obtain ⟨b, hb, hab⟩ := mem_image.1 hz'
  have hsupp : ∀ e ∈ C, ∀ x ∈ e, x ∈ supp C := fun e he x hx => mem_supp.2 ⟨e, he, hx⟩
  have : b = a := by
    induction a using Sym2.ind with
    | _ a₁ a₂ =>
      induction b using Sym2.ind with
      | _ b₁ b₂ =>
        simp only [Sym2.map_mk] at hab
        have ha₁ := hsupp _ (hA ha) a₁ (Sym2.mem_mk_left _ _)
        have ha₂ := hsupp _ (hA ha) a₂ (Sym2.mem_mk_right _ _)
        have hb₁ := hsupp _ (hB hb) b₁ (Sym2.mem_mk_left _ _)
        have hb₂ := hsupp _ (hB hb) b₂ (Sym2.mem_mk_right _ _)
        rcases Sym2.eq_iff.1 hab with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [hinj _ hb₁ _ ha₁ h1, hinj _ hb₂ _ ha₂ h2]
        · rw [hinj _ hb₁ _ ha₂ h1, hinj _ hb₂ _ ha₁ h2, Sym2.eq_swap]
  subst this
  exact disjoint_left.1 h ha hb

namespace Theta

/-- The constant multigraph. -/
def Ncst (k N : ℕ) : MG k := fun _ => N

theorem val_Ncst_sub {N : ℕ} {I : MG k} {α β : KVert k} (hc : α.2 ≠ β.2) :
    (Ncst k N - I).val α β = N - I.val α β := by
  unfold MG.val Ncst
  split_ifs with h1 h2
  · rfl
  · rfl
  · omega

/-- **Propositions 10.5 and 10.6, the counting.** -/
theorem edge_balance_count (part : W → Fin 3) (P : ℕ → Finset W) {N ℓ D c : ℕ}
    (hN : ∀ I : MG k, I.Irreducible → I ≤ Ncst k N)
    (hcell : ∀ v v' : KVert k, v ≠ v' → Disjoint (cell part P v) (cell part P v'))
    (f : ℕ → ℕ → W) (hf : ∀ s < ℓ, IsEmb part P (bl 0 (Ncst k N)) (f s))
    (hJd : ∀ s < ℓ, ∀ s' < ℓ, s ≠ s' → Disjoint ((Th (bl 0 (Ncst k N))).image (Sym2.map (f s)))
      ((Th (bl 0 (Ncst k N))).image (Sym2.map (f s'))))
    (H : Finset (Sym2 W))
    (hHJ : ∀ s < ℓ, Disjoint H ((Th (bl 0 (Ncst k N))).image (Sym2.map (f s))))
    (hcover : ∀ j : Fin 3, cls part univ j = (range k).biUnion fun i => cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hdiv : ∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
      dg H v (cls part univ j) = dg H v (cls part univ j'))
    (hcs : ∀ v : KVert k, #(cell part P v) ≤ c)
    (hP2 : ∀ (i : Fin k) (v : W) (j j' : Fin 3), j ≠ part v → j' ≠ part v →
      dg H v (cls part (P i) j) ≤ dg H v (cls part (P i) j') + D)
    (hℓ : 9 * k ^ 2 * (3 * (D * c)) ≤ ℓ) :
    ∃ ℓ' ≤ ℓ, ∃ I : ℕ → MG k, (∀ s < ℓ', (I s).Irreducible) ∧ ∃ g : Fin k → Fin k → ℕ,
      ∀ α β : KVert k, α.1 ≠ β.1 → α.2 ≠ β.2 →
        eAB (H ∪ (range ℓ').biUnion fun s => (Th (bl (I s) (Ncst k N))).image (Sym2.map (f s)))
          (cell part P α) (cell part P β) = g α.1 β.1 := by
  obtain ⟨L, hL, hsum, hlen⟩ := excess_decomp part P H hcover hdisjP hdiv hcs hP2
  set ℓ' := L.length
  set I : ℕ → MG k := fun s => L.getD s 0 with hI
  have hIrr : ∀ s < ℓ', (I s).Irreducible := fun s hs => by
    simp only [hI, List.getD_eq_getElem _ _ hs]
    exact hL _ (List.getElem_mem hs)
  have hℓ' : ℓ' ≤ ℓ := hlen.trans hℓ
  have hIN : ∀ s < ℓ', I s ≤ Ncst k N := fun s hs => hN _ (hIrr s hs)
  have hsub : ∀ s < ℓ', bl (I s) (Ncst k N) ⊆ bl 0 (Ncst k N) := fun s hs =>
    bl_mono (fun _ => Nat.zero_le _) le_rfl
  set Y : ℕ → Finset (Sym2 W) := fun s => (Th (bl (I s) (Ncst k N))).image (Sym2.map (f s))
  have hYJ : ∀ s < ℓ', Y s ⊆ (Th (bl 0 (Ncst k N))).image (Sym2.map (f s)) := fun s hs =>
    image_subset_image (Th_mono (hsub s hs))
  have hYd : ((range ℓ' : Finset ℕ) : Set ℕ).PairwiseDisjoint Y := by
    intro s hs s' hs' hne
    have hs := mem_range.1 (mem_coe.1 hs)
    have hs' := mem_range.1 (mem_coe.1 hs')
    exact (hJd s (by omega) s' (by omega) hne).mono (hYJ s hs) (hYJ s' hs')
  have hHY : Disjoint H ((range ℓ').biUnion Y) := by
    rw [disjoint_biUnion_right]
    intro s hs
    have hs := mem_range.1 hs
    exact (hHJ s (by omega)).mono_right (hYJ s hs)
  refine ⟨ℓ', hℓ', I, hIrr, fun i₁ i₂ => pmin part P H i₁ i₂ +
    ∑ s ∈ range ℓ', (Epart (mult (bl (I s) (Ncst k N))) i₁ i₂ + N), fun α β hp hc => ?_⟩
  rw [eAB_union hHY, eAB_biUnion hYd, eAB_eq_excess part P H hc]
  -- each piece
  have hpiece : ∀ s ∈ range ℓ', eAB (Y s) (cell part P α) (cell part P β) + (I s).val α β =
      Epart (mult (bl (I s) (Ncst k N))) α.1 β.1 + N := by
    intro s hs
    have hs := mem_range.1 hs
    rw [eAB_J (ord_bl 0 (Ncst k N)) (hf s (by omega)) hcell (hsub s hs) hp hc, val_mult_bl,
      val_Ncst_sub hc]
    have hle : (I s).val α β ≤ N := by
      have := MG.val_le (hIN s hs) α β
      have h2 : (Ncst k N).val α β ≤ N := by
        unfold MG.val Ncst; split_ifs <;> omega
      omega
    omega
  have hsumv : ∑ s ∈ range ℓ', (I s).val α β = (excess part P k H).val α β := by
    rw [← MG.val_sum, show ∑ s ∈ range ℓ', I s = L.sum from MG.sum_range_getD L, hsum]
  have htot : ∑ s ∈ range ℓ', eAB (Y s) (cell part P α) (cell part P β) +
      (excess part P k H).val α β =
        ∑ s ∈ range ℓ', (Epart (mult (bl (I s) (Ncst k N))) α.1 β.1 + N) := by
    rw [← hsumv, ← sum_add_distrib]
    exact sum_congr rfl hpiece
  show _ = pmin part P H α.1 β.1 +
    ∑ s ∈ range ℓ', (Epart (mult (bl (I s) (Ncst k N))) α.1 β.1 + N)
  omega

end Theta

/-- **Proposition 10.6, the decomposition.** Let `B` be the disjoint union of units `Q s`, `s < ℓ`,
each with a triangle decomposition, and let `Y s ⊆ Q s` for `s < ℓ'` be such that every `Q s \ Y s`
has a triangle decomposition (in the application `Q s` is the copy `J_s` with its absorbers and
`Y s` is `J_s - θ(I_s)`). Then `B` minus the union of the `Y s` has a triangle decomposition. -/
theorem hasTriDecomp_sdiff_units {ℓ ℓ' : ℕ} (hℓ' : ℓ' ≤ ℓ) (Q Y : ℕ → Finset (Sym2 W))
    (hQd : ∀ s < ℓ, ∀ s' < ℓ, s ≠ s' → Disjoint (Q s) (Q s'))
    (hYQ : ∀ s < ℓ', Y s ⊆ Q s)
    (hQ : ∀ s < ℓ, HasTriDecomp (Q s)) (hQY : ∀ s < ℓ', HasTriDecomp (Q s \ Y s)) :
    (range ℓ').biUnion Y ⊆ (range ℓ).biUnion Q ∧
      HasTriDecomp ((range ℓ).biUnion Q \ (range ℓ').biUnion Y) := by
  classical
  refine ⟨fun z hz => ?_, ?_⟩
  · obtain ⟨s, hs, hz⟩ := mem_biUnion.1 hz
    have hs := mem_range.1 hs
    exact mem_biUnion.2 ⟨s, mem_range.2 (by omega), hYQ s hs hz⟩
  have hset : (range ℓ).biUnion Q \ (range ℓ').biUnion Y =
      (range ℓ).biUnion fun s => if s < ℓ' then Q s \ Y s else Q s := by
    ext z
    simp only [mem_sdiff, mem_biUnion, mem_range, not_exists, not_and]
    constructor
    · rintro ⟨⟨s, hs, hz⟩, hY⟩
      refine ⟨s, hs, ?_⟩
      split_ifs with h
      · exact mem_sdiff.2 ⟨hz, hY s h⟩
      · exact hz
    · rintro ⟨s, hs, hz⟩
      have hzQ : z ∈ Q s := by
        split_ifs at hz
        · exact (mem_sdiff.1 hz).1
        · exact hz
      refine ⟨⟨s, hs, hzQ⟩, fun s' hs' hzY => ?_⟩
      have hss : s' = s := by
        by_contra hne
        exact disjoint_left.1 (hQd s' (by omega) s hs hne) (hYQ s' hs' hzY) hzQ
      subst hss
      rw [if_pos hs'] at hz
      exact (mem_sdiff.1 hz).2 hzY
  rw [hset]
  refine HasTriDecomp.biUnion (fun s hs => ?_) (fun s hs s' hs' hne => ?_)
  · have hs := mem_range.1 hs
    split_ifs with h
    · exact hQY s h
    · exact hQ s hs
  · have hs := mem_range.1 (mem_coe.1 hs)
    have hs' := mem_range.1 (mem_coe.1 hs')
    have hsub : ∀ t, (if t < ℓ' then Q t \ Y t else Q t) ⊆ Q t := fun t => by
      split_ifs
      · exact sdiff_subset
      · exact le_rfl
    exact (hQd s hs s' hs' hne).mono (hsub s) (hsub s')

end BKLOT
