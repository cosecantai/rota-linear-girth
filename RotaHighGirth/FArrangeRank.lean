module
public import RotaHighGirth.FArrangeHall

/-! Extend the selected labels to bases over the current intersection.
Capacity is applied to indexed occurrences of these selected labels. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Arrange
open Finset RotaAllocation RotaRectangular
open scoped Classical
variable {E : Type*} [DecidableEq E] {t n K q : ℕ}
    {D S : Fin t → Finset E} {f : Fin t → E → Fin n} {C : Finset (Fin n)}
    {ρ : Finset E → ℕ} {J : Finset E}

def over (ρ : Finset E → ℕ) (J U : Finset E) := ρ (J ∪ U) - ρ J

theorem overLaw (law : RankLaw ρ) (J : Finset E) :
    RankLaw (over ρ J) := Exclusions.contractLaw law J

theorem overShrink (law : RankLaw ρ) {A U : Finset E} (sub : A ⊆ J)
    (ind : over ρ J U = U.card) : over ρ A U = U.card := by
  apply le_antisymm ((overLaw law A).bound U)
  have h := law.sub (A ∪ U) J
  have inc : A ⊆ (A ∪ U) ∩ J := subset_inter subset_union_left sub
  have low := law.mono inc
  have hi := law.mono (show J ∪ U ⊆ (A ∪ U) ∪ J from
    union_subset subset_union_right (subset_union_right.trans subset_union_left))
  unfold over at *
  omega

theorem chooseRow [Fintype E] (law : RankLaw ρ) (full : ρ univ = n)
    (J S D : Finset E) (row : ρ D = n) (sub : S ⊆ D)
    (ind : over ρ J S = S.card) :
    ∃ T, S ⊆ T ∧ T ⊆ D ∧ over ρ J T = T.card ∧ T.card = n - ρ J := by
  let w (x : E) : ℝ := if x ∈ S then 1 else 0
  obtain ⟨T,inD,rank,sat⟩ := greedyCuts (overLaw law J) w D
  have one : cut w 1 = S := by ext x; by_cases h : x ∈ S <;> simp [w,h]
  have zero : cut w 0 = univ := by
    ext x
    by_cases m : x ∈ S <;> simp [w,m]
  have keep := sat 1
  rw [one,inter_eq_right.mpr sub,ind] at keep
  have extend : S ⊆ T :=
    (show S ⊆ T ∩ S by rw [eq_of_subset_of_card_le inter_subset_right keep.le]).trans
      inter_subset_left
  have size := sat 0
  rw [zero,inter_univ,inter_univ] at size
  have top : ρ (J ∪ D) = n :=
    le_antisymm ((law.mono (subset_univ _)).trans_eq full)
      (row.symm.trans_le (law.mono subset_union_right))
  exact ⟨T,extend,inD,rank,size.symm.trans (by unfold over; rw [top])⟩

theorem pullback {X : Type*} [DecidableEq X] (law : RankLaw ρ) (π : X → E) :
    RankLaw (fun A => ρ (A.image π)) := by
  refine ⟨fun _ => (law.bound _).trans card_image_le,fun _ _ h => law.mono (image_mono π h),?_⟩
  intro A B
  rw [image_union]
  apply le_trans _ (law.sub (A.image π) (B.image π))
  apply Nat.add_le_add_right
  apply law.mono
  intro y hy
  obtain ⟨x,m,rfl⟩ := mem_image.mp hy
  exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_inter.mp m).1,mem_image_of_mem _ (mem_inter.mp m).2⟩

theorem selectedRank [Fintype E] (law : RankLaw ρ) (full : ρ univ = n)
    (tp : 0 < t) (eq : q = n - ρ J)
    (π : (Fin t × Fin q) → E)
    (row : ∀ i, over ρ J (univ.image fun k : Fin q => π (i,k)) = q) :
    RowRank t q (fun U => over ρ J (U.image π)) := by
  let r := fun U : Finset ((Fin t × Fin q)) => over ρ J (U.image π)
  have law' : RankLaw r := pullback (overLaw law J) π
  have er i : r (Capacity.row q i) = q := by
    unfold r Capacity.row
    rw [image_image]
    exact row i
  refine ⟨law',?_,er,?_⟩
  · change r univ = q
    apply le_antisymm
    · unfold r over
      exact (Nat.sub_le_sub_right ((law.mono (subset_univ _)).trans_eq full) _).trans_eq eq.symm
    exact (er ⟨0,tp⟩).symm.trans_le (law'.mono (subset_univ _))
  intro x
  have m : {x} ⊆ Capacity.row q x.1 := singleton_subset_iff.mpr (Capacity.mem_row.mpr rfl)
  exact (indepSubset law' ((er x.1).trans (Capacity.row_card q x.1).symm) m).trans (card_singleton _)

theorem width (q t : ℕ) (tp : 0 < t) :
    let b := 3*q/t + 1
    (q-1)/b + (2*q-1)/b ≤ t ∧ t*b ≤ 3*q+t := by
  let b := 3*q/t + 1
  have a := Nat.div_mul_le_self (3*q) t
  have bnd : 3*q ≤ t*b := by
    unfold b
    exact (Nat.lt_mul_div_succ (3*q) tp).le
  constructor
  · change (q-1)/b + (2*q-1)/b ≤ t
    apply Nat.le_of_mul_le_mul_right _ (show 0 < b by exact Nat.succ_pos _)
    rw [add_mul]
    have := Nat.div_mul_le_self (q-1) b
    have := Nat.div_mul_le_self (2*q-1) b
    omega
  rw [mul_add,mul_one,mul_comm t]
  exact Nat.add_le_add_right a _

end RotaHighGirth.Growing.Arrange
