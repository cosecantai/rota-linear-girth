module
public import RotaHighGirth.GrowingReady

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H T W G Y : Finset E} {X : Finset (Fin n)} {i₀ : Fin n} {b : ℕ}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

/-- The total increase of |H ∪ S| in a placement can be computed
solely from the inventories of free labels outside H. -/
theorem PartialRows.outsideMass (h : PartialRows B R S O L) (H : Finset E) :
    (∑ j, (H ∪ S j).card) + (∑ i, (R i \ H).card) + (∑ i, (H ∩ B i).card) =
      n*H.card + n*n := by
  have c := sum_congr (s₁ := univ) rfl fun j _ => card_union_add_card_inter H (S j)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at c
  have r := sum_congr (s₁ := univ) rfl fun i _ => card_sdiff_add_card_inter (R i) H
  simp only [inter_comm _ H,sum_add_distrib] at r
  have f := sum_congr (s₁ := H) rfl fun x _ => h.frequencies x
  rw [sum_add_distrib,← sumFrequency,← sumFrequency,← sumFrequency] at f
  have := h.lockedTotal
  omega

variable {O₁ : Fin n → Fin n → E} {L₁ : Fin n → Finset (Fin n)}

theorem PartialRows.extraCounts (h : PartialRows B (freeRows B H T X O L) S O₁ L₁)
    {O₂ : Fin n → Fin n → E} {L₂ : Fin n → Finset (Fin n)}
    (u : PartialRows B (regularRows B H X) C O₂ L₂)
    {d : ℕ} (more : ∀ j, S j ⊆ C j) (cap : ∀ j, (C j).card ≤ (S j).card + d) :
    ∃ Q : Fin n → ℕ, (∀ j, (H ∪ C j).card = (H ∪ S j).card + Q j) ∧
      (∀ j, Q j ≤ d) ∧ ∑ j, Q j = sparseTotal B H T O L := by
  let Q (j : Fin n) := (H ∪ C j).card - (H ∪ S j).card
  have eq (j : Fin n) : (H ∪ C j).card = (H ∪ S j).card + Q j :=
    (Nat.add_sub_of_le (card_le_card (union_subset_union (Subset.refl _) (more j)))).symm
  refine ⟨Q,eq,?_,?_⟩
  · intro j
    have a := card_union_add_card_inter H (C j)
    have b := card_union_add_card_inter H (S j)
    have c := card_le_card (inter_subset_inter (Subset.refl H) (more j))
    have := eq j
    have := cap j
    omega
  have a := h.outsideMass H
  simp only [freeRows_sparse] at a
  have b := u.outsideMass H
  have done (i : Fin n) : regularRows B H X i \ H = ∅ := by
    apply sdiff_eq_empty_iff_subset.mpr
    unfold regularRows
    split
    · exact empty_subset _
    exact inter_subset_right
  simp only [done,card_empty,sum_const_zero,add_zero,eq,sum_add_distrib] at b
  unfold sparseTotal
  omega

theorem PartialRows.lockedInside (h : PartialRows B (regularRows B H X) S O L) (j : Fin n) :
    (H ∩ S j).card ≤ X.card := by
  refine le_trans (card_le_card (show H ∩ S j ⊆ X.image (O j) from ?_)) card_image_le
  intro x hx
  rw [h.col] at hx
  obtain ⟨hh,hs⟩ := mem_inter.mp hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
  refine mem_image.mpr ⟨i,?_,rfl⟩
  by_contra out
  let F := (taken L i).image fun l => O l i
  have inF : O j i ∈ F := mem_image.mpr ⟨j,mem_taken.mpr hi,rfl⟩
  have eq : B i = F ∪ regularRows B H X i := h.row i
  have size : (F ∪ regularRows B H X i).card = n := by rw [← eq,h.bases]
  have le : F.card ≤ (taken L i).card := card_image_le
  have := h.sizes i
  have := card_union_le F (regularRows B H X i)
  have dis : Disjoint F (regularRows B H X i) := card_union_eq_card_add_card.mp (by omega)
  apply disjoint_left.mp dis inF
  rw [regularRows,ite_eq_right out,eq]
  exact mem_inter.mpr ⟨mem_union_left _ inF,hh⟩

end RotaHighGirth.Growing
