module
public import RotaHighGirth.MarkedSearch

/-! Induct on the marks, removing one occurrence, filling the resulting
vacancy with the new mark active, then balancing before the next step. -/

@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Marked
variable {m r k : ℕ} {μ : Finset (Occ m r) → ℕ} {P Q : Board m r}
  {M R : Finset (Occ m r)} {b j : Fin m} {x : Occ m r}
  {L : Finset (Fin m)} {f : Occ m r → Fin m}

theorem partitionMarked (law : RowRank m r μ) (wide : 15*k ≤ m)
    (small : ∀ i : Fin m, count M (row r i) ≤ k) :
    ∃ Q, Fit M μ Q ∧ used Q = univ ∧ ∀ j, count M (Q j) ≤ 2*k-1 := by
  have bound (D : Finset (Occ m r)) (i : Fin m) : load D i ≤ r :=
    (card_le_card inter_subset_right).trans_eq (row_card r i)
  induction M using Finset.induction_on with
  | empty =>
    refine ⟨row r,⟨⟨fun i => (law.rows i).trans (row_card r i).symm,
      fun i => bound _,fun h g => (mem_row.mp h).symm.trans (mem_row.mp g)⟩,?_⟩,?_,?_⟩
    · simp [sep]
    · exact eq_univ_of_forall fun e => mem_used.mpr ⟨e.1,mem_row.mpr rfl⟩
    · simp [count]
  | @insert x M fresh ih =>
    have pos : 1 ≤ k := by
      apply le_trans _ (small x.1)
      exact card_pos.mpr ⟨x,mem_inter.mpr ⟨mem_row.mpr rfl,mem_insert_self ..⟩⟩
    have oldsmall : ∀ i, count M (row r i) ≤ k :=
      fun i => (card_le_card (inter_subset_inter (Subset.refl _) (subset_insert x M))).trans (small i)
    obtain ⟨Q,fit,all,cap⟩ := ih oldsmall
    obtain ⟨b,hb⟩ := mem_used.mp (show x ∈ used Q by rw [all]; exact mem_univ _)
    let P := fun i => (Q i).erase x
    have eq (i) : P i ∩ insert x M = Q i ∩ M := by
      ext e
      by_cases hx : e = x <;> simp [P,hx,fresh]
    have fit' : Fit (insert x M) μ P := by
      refine ⟨⟨fun i => indepSubset law.toRankLaw (fit.ind i) (erase_subset ..),
        fun i => bound _,fun h g => fit.unique (mem_of_mem_erase h) (mem_of_mem_erase g)⟩,?_⟩
      intro i
      unfold sep
      rw [eq]
      exact fit.separate i
    obtain ⟨L,_,sz⟩ := exists_subset_card_eq
      (show 5*k ≤ (univ : Finset (Fin m)).card by simp; omega)
    have setup : Setup k μ (insert x M) P L :=
      ⟨law,fit',sz,pos,wide,small,fun i => by unfold count; rw [eq]; exact cap i⟩
    have short : (P b).card + 1 = r := (card_erase_add_one hb).trans (fit.full law all b)
    have full (i) (ne : i ≠ b) : (P i).card = r := by
      unfold P
      rw [erase_eq_of_notMem (fun hi => ne (fit.unique hi hb)),fit.full law all]
    have left : used P = univ.erase x := by
      ext e
      have he : ∃ i, e ∈ Q i := mem_used.mp (all ▸ mem_univ _)
      simp only [mem_used,P,mem_erase,mem_univ,and_true,exists_and_left,he]
    obtain ⟨V,v,more⟩ := setup.fill short full (by
      rw [left]; exact fun h => notMem_erase _ _ (h.symm ▸ mem_univ x))
    have covered : used V = univ := by
      apply eq_of_subset_of_card_le (subset_univ _)
      have hh := card_lt_card more
      rw [left] at hh
      have := card_erase_add_one (mem_univ x)
      omega
    exact balance law v covered small pos

variable {α : Type*}

/-- Part B for indexed occurrences. No disjointness of the input bases is required. -/
theorem markedBases (N : Matroid α) (π : Occ m r → α)
    (rank : N.eRank = r) (rows : ∀ i, N.IsBase (Set.range fun t => π (i,t)))
    (pos : 0 < m) (wide : 15*k ≤ m) (small : ∀ i, count M (row r i) ≤ k) :
    ∃ Q : Board m r, Partition univ Q ∧ ∀ j, (Q j).card = r ∧
      sep M (Q j) ∧ count M (Q j) ≤ 2*k-1 ∧
      Set.InjOn π ↑(Q j) ∧ N.IsBase (π '' (Q j : Set (Occ m r))) := by
  have law := rankOfRows N π pos rank rows
  obtain ⟨Q,fit,all,cap⟩ := partitionMarked law wide small
  refine ⟨Q,all ▸ fit.part,fun j => ?_⟩
  have size := fit.full law all j
  have ind := fit.ind j
  have hr : N.eRk (π '' (Q j : Set (Occ m r))) = (Q j).card := by
    rw [← occRank_cast,ind,size]
  have same : (π '' (Q j : Set (Occ m r))).encard = (Q j : Set (Occ m r)).encard := by
    refine le_antisymm (Set.encard_image_le _ _) ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ← hr]
    exact N.eRk_le_encard _
  have hfin := (Q j).finite_toSet.image π
  have hind : N.Indep (π '' (Q j : Set (Occ m r))) :=
    (Matroid.indep_iff_eRk_eq_encard_of_finite hfin).mpr
      (by rw [hr,same,Set.encard_coe_eq_coe_finsetCard])
  exact ⟨size,fit.separate j,cap j,(Q j).finite_toSet.injOn_of_encard_image_eq same,
    hind.isBase_of_eRk_ge hfin (by rw [rank,hr,size])⟩
end RotaHighGirth.Marked
