module
public import RotaHighGirth.FArrangeGroups
public import RotaHighGirth.ExteriorSupply
public import RotaHighGirth.EInstallSpec

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid RotaAllocation RotaRectangular RotaRectangular.Capacity Arrange
open scoped Classical
variable {E : Type*} [DecidableEq E] {n h m r q a : ℕ} {B : Fin n → Finset E}
  {ρ : Finset E → ℕ} {F : Finset E}

/-- Add a units of free capacity to the contracted rank on *labels*. -/
def stretch (ρ : Finset E → ℕ) (a : ℕ) (X : Finset E) := min X.card (ρ X + a)

theorem stretchLaw (law : RankLaw ρ) (a : ℕ) : RankLaw (stretch ρ a) := by
  refine ⟨fun _ => min_le_left _ _,fun _ _ sub =>
    min_le_min (card_le_card sub) (Nat.add_le_add_right (law.mono sub) _),?_⟩
  have inc (S T : Finset E) : ρ (S ∪ T) + (S ∩ T).card ≤ ρ S + T.card := by
    have h := law.sub S (T \ S)
    have le := law.bound (T \ S)
    have eq : S ∪ (T \ S) = S ∪ T := by ext; simp
    rw [eq] at h
    have sz := card_sdiff_add_card_inter T S
    rw [inter_comm] at sz
    omega
  intro S T
  have a₁ := inc S T
  have a₂ := inc T S
  rw [union_comm,inter_comm] at a₂
  have s := law.sub S T
  have c := card_union_add_card_inter S T
  unfold stretch
  omega

/-- Padding uses elements of F, so deleting every dummy still leaves a
spanning set over F. -/
theorem paddedRows [Fintype E] (law : RankLaw ρ) (full : ρ univ = n)
    (π : Fin m × Fin r → E) (pos : 0 < m) (size : r = n - ρ F + a)
    (rows : ∀ i, ((row r i).image π).card = r ∧ ρ (F ∪ (row r i).image π) = n) :
    RowRank m r (fun X => stretch (over ρ F) a (X.image π)) := by
  let μ (X : Finset (Fin m × Fin r)) := stretch (over ρ F) a (X.image π)
  have h := pullback (stretchLaw (overLaw law F) a) π
  have er (i) : μ (row r i) = r := by
    unfold μ stretch over
    rw [(rows i).1,(rows i).2,← size,min_self]
  refine ⟨h,?_,er,?_⟩
  · change μ univ = r
    apply le_antisymm
    · have le := (law.mono (subset_univ (F ∪ univ.image π))).trans_eq full
      exact (min_le_right _ _).trans (show over ρ F (univ.image π) + a ≤ r by
        unfold over; omega)
    exact (er ⟨0,pos⟩).symm.trans_le (h.mono (subset_univ _))
  intro x
  have sx : {x} ⊆ row r x.1 := singleton_subset_iff.mpr (mem_row.mpr rfl)
  exact (indepSubset h ((er x.1).trans (row_card r x.1).symm) sx).trans (card_singleton _)

/-- The capped partition theorem with capacity one and the stretched rank. -/
theorem paddedPartition [Fintype E] (law : RankLaw ρ) (full : ρ univ = n)
    (π : Fin m × Fin r → E) (pos : 0 < m) (size : r = n - ρ F + a)
    (rows : ∀ i, ((row r i).image π).card = r ∧ ρ (F ∪ (row r i).image π) = n)
    (width : 3*r ≤ m) :
    ∃ Q : Board m r, Partition univ Q ∧ ∀ j, (Q j).card = r ∧
      Set.InjOn (Prod.fst : Fin m × Fin r → Fin m) ↑(Q j) ∧ Set.InjOn π ↑(Q j) ∧ ρ (F ∪ (Q j).image π) = n := by
  obtain ⟨Q,part,ok⟩ := Capacity.partition (paddedRows law full π pos size rows)
    (c := 1) (by decide) (by simp;omega)
  refine ⟨Q,part,fun j => ?_⟩
  obtain ⟨sz,cap,eq⟩ := ok j
  have sh := (law.mono (subset_univ (F ∪ (Q j).image π))).trans_eq full
  have up := law.mono (show F ⊆ F ∪ (Q j).image π from subset_union_left)
  have lo := (law.mono (subset_univ F)).trans_eq full
  change stretch (over ρ F) a ((Q j).image π) = r at eq
  unfold stretch over at eq
  refine ⟨sz,?_,card_image_iff.mp (le_antisymm card_image_le (by omega)),by omega⟩
  intro x hx y hy he
  exact card_le_one.mp (cap x.1) x (mem_inter.mpr ⟨hx,mem_row.mpr rfl⟩)
    y (mem_inter.mpr ⟨hy,mem_row.mpr he.symm⟩)

end RotaHighGirth.Growing.ESpread
