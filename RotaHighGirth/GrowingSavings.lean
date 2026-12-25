module

public import RotaHighGirth.GrowingProject

/-! Rank tests for one column after deleting a requested subset of the
frequent labels. Physical and virtual entries may overlap the deleted set. -/

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k e : ℕ}
variable {H Y G S V : Finset E}

omit [DecidableEq E] in
private theorem rankFinite (M : Matroid E) (A : Finset E) :
    M.eRk A ≠ ⊤ :=
  ((M.eRk_le_encard A).trans_lt A.finite_toSet.encard_lt_top).ne

/-- The labels of Y still physically present in S must be added back to
the naive count. This identity allows overlap even at the threshold. -/
theorem cardAfterDeletion (sub : Y ⊆ H) :
    ((H \ Y) ∪ S).card + Y.card = (H ∪ S).card + (Y ∩ S).card := by
  have sub' : Y \ S ⊆ H ∪ S := (sdiff_subset.trans sub).trans subset_union_left
  have eq : (H ∪ S) \ (Y \ S) = (H \ Y) ∪ S := by
    ext x
    by_cases hx : x ∈ S <;> simp [hx]
  have count := card_sdiff_add_card_eq_card sub'
  rw [eq] at count
  have := card_sdiff_add_card_inter Y S
  omega

/-- The middle range in Part I.6. The bound holds without any upper or
lower restriction on the deletion size. -/
theorem middleDeletion (hg : Girth M n k) (ground : (↑(H ∪ S) : Set E) ⊆ M.E)
    (sub : Y ⊆ H) (size : n + e ≤ (H ∪ S).card) :
    n - (M.eRk (↑((H \ Y) ∪ S) : Set E)).toNat ≤ max k (Y.card - e) := by
  have g : (↑((H \ Y) ∪ S) : Set E) ⊆ M.E :=
    (coe_subset.mpr (union_subset_union sdiff_subset (Subset.refl S))).trans ground
  have h := ENat.toNat_le_toNat (projectRankLower hg g) (rankFinite M _)
  rw [ENat.toNat_natCast] at h
  have := cardAfterDeletion (S := S) sub
  omega

/-- Saving in a form suited to summing over columns. -/
theorem middleSaving (hg : Girth M n k) (ground : (↑(H ∪ S) : Set E) ⊆ M.E)
    (sub : Y ⊆ H) (size : n + e ≤ (H ∪ S).card) (hk : k ≤ Y.card) :
    n - (M.eRk (↑((H \ Y) ∪ S) : Set E)).toNat + min (Y.card - k) e ≤ Y.card := by
  have := middleDeletion hg ground sub size
  omega

/-- In the strip just before independence is guaranteed, all the excess
still counts as a saving, regardless of overlap with the physical labels. -/
theorem stripSaving (hg : Girth M n k) (ground : (↑(H ∪ S) : Set E) ⊆ M.E)
    (sub : Y ⊆ H) (size : n + e ≤ (H ∪ S).card) (big : k + e ≤ Y.card) :
    n - (M.eRk (↑((H \ Y) ∪ S) : Set E)).toNat + e ≤ Y.card := by
  have := middleSaving hg ground sub size (by omega)
  rwa [min_eq_right (show e ≤ Y.card - k by omega)] at this

/-- For large deletions the union is independent. Its rank gain over S is
exactly the number of survivors outside S. -/
theorem largeDeletion (hg : Girth M n k) (ground : (↑(H ∪ S) : Set E) ⊆ M.E)
    (sub : Y ⊆ H) (size : (H ∪ S).card ≤ n + e)
    (big : k + e + (Y ∩ S).card ≤ Y.card) :
    M.Indep (↑((H \ Y) ∪ S) : Set E) ∧
    (M.eRk (↑((H \ Y) ∪ S) : Set E)).toNat + ((H \ Y) ∩ S).card =
      S.card + (H \ Y).card := by
  have g : (↑((H \ Y) ∪ S) : Set E) ⊆ M.E :=
    (coe_subset.mpr (union_subset_union sdiff_subset (Subset.refl S))).trans ground
  have count := cardAfterDeletion (S := S) sub
  have hi := smallIndep hg g (by omega)
  refine ⟨hi, ?_⟩
  rw [hi.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, ENat.toNat_natCast,
    card_union_add_card_inter, add_comm]

/-- Restoring only the deleted protected and virtual labels suffices to
span. The rank loss is at most the number of restored labels. -/
theorem smallDeletion (rk : M.eRank = n) (g : G ⊆ H) (v : V ⊆ H)
    (span : M.Spanning (↑(G ∪ S ∪ V) : Set E)) :
    n - (M.eRk (↑((H \ Y) ∪ S) : Set E)).toNat ≤ (Y ∩ G).card + (V ∩ Y).card := by
  let A := (H \ Y) ∪ S
  let D := (Y ∩ G) ∪ (V ∩ Y)
  have cover : (↑(G ∪ S ∪ V) : Set E) ⊆ (A : Set E) ∪ D := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · rcases mem_union.mp h with h | h
      · by_cases xy : x ∈ Y
        · exact Or.inr (mem_union_left _ (mem_inter.mpr ⟨xy,h⟩))
        exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨g h,xy⟩))
      exact Or.inl (mem_union_right _ h)
    by_cases xy : x ∈ Y
    · exact Or.inr (mem_union_right _ (mem_inter.mpr ⟨h,xy⟩))
    exact Or.inl (mem_union_left _ (mem_sdiff.mpr ⟨v h,xy⟩))
  have step := (M.eRk_mono cover).trans (M.eRk_union_le_eRk_add_encard A D)
  rw [span.eRk_eq, rk, Set.encard_coe_eq_coe_finsetCard,
    ← ENat.natCast_toNat (rankFinite M A), ← ENat.natCast_add, ENat.natCast_le_natCast] at step
  have cost : D.card ≤ (Y ∩ G).card + (V ∩ Y).card := card_union_le _ _
  change n - (M.eRk A).toNat ≤ _
  omega

/-- If one tested protected label can be deleted at no rank cost, only
the other protected labels and the virtual labels need to be restored. -/
theorem smallSaving (rk : M.eRank = n) (g : G ⊆ H) (v : V ⊆ H)
    (save : ∃ x ∈ Y ∩ G, M.Spanning (↑(G.erase x ∪ S ∪ V) : Set E)) :
    n - (M.eRk (↑((H \ Y) ∪ S) : Set E)).toNat + 1 ≤
      (Y ∩ G).card + (V ∩ Y).card := by
  obtain ⟨x,hx,span⟩ := save
  have h := smallDeletion (Y := Y) rk ((erase_subset x G).trans g) v span
  rw [inter_erase] at h
  have := card_erase_add_one hx
  omega

end RotaHighGirth.Growing
