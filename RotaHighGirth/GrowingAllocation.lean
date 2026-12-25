module

public import RotaHighGirth.GrowingOptimal
public import RotaRectangular.Allocation

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E I : Type*} [DecidableEq E] [DecidableEq I] {M : Matroid E} {n : ℕ}
variable {A C H Y : Finset E} {S : Fin n → Finset E}

omit [DecidableEq E] in
theorem rankMono (le : A ⊆ C) : rank M A ≤ rank M C := by
  apply ENat.natCast_le_natCast.mp
  rw [rankCast,rankCast]
  exact M.eRk_mono (coe_subset.mpr le)

omit [DecidableEq E] in
theorem rankBound (rk : M.eRank = n) (A : Finset E) : rank M A ≤ n := by
  apply ENat.natCast_le_natCast.mp
  rw [rankCast,← rk]
  exact M.eRk_le_eRank _

/-- Gain in rank after adjoining a set of distinct occurrence copies.
Repeated labels and copies already in A need no separate preprocessing. -/
noncomputable def gain (M : Matroid E) (A : Finset E) (p : I → E) (U : Finset I) :=
  rank M (U.image p ∪ A) - A.card

theorem gainLaw (p : I → E) (ind : M.Indep A) : RankLaw (gain M A p) := by
  constructor
  · intro U
    have a := rank_le (M := M) (A := U.image p ∪ A)
    have b := card_union_le (U.image p) A
    have c : (U.image p).card ≤ U.card := card_image_le
    unfold gain
    omega
  · intro U V le
    exact Nat.sub_le_sub_right (rankMono (union_subset_union (image_mono p le) Subset.rfl)) _
  · intro U V
    let X := U.image p ∪ A
    let Y := V.image p ∪ A
    have sub : (U ∩ V).image p ∪ A ⊆ X ∩ Y :=
      subset_inter (union_subset_union (image_mono p inter_subset_left) Subset.rfl)
        (union_subset_union (image_mono p inter_subset_right) Subset.rfl)
    have eq : (U ∪ V).image p ∪ A = X ∪ Y := by
      simp [X,Y,image_union,union_left_comm,union_comm]
    have sm : rank M (X ∩ Y) + rank M (X ∪ Y) ≤ rank M X + rank M Y := by
      apply ENat.natCast_le_natCast.mp
      rw [Nat.cast_add,Nat.cast_add,rankCast,rankCast,rankCast,rankCast,coe_union,coe_inter]
      exact M.eRk_inter_add_eRk_union_le _ _
    have a := rankMono (M := M) sub
    have b (T : Finset I) : A.card ≤ rank M (T.image p ∪ A) := by
      simpa only [rank_indep.mpr ind] using
        (rankMono (M := M) (subset_union_right (s₁ := T.image p) (s₂ := A)))
    have lo := b (U ∩ V)
    have hi := b (U ∪ V)
    unfold gain
    rw [eq] at hi ⊢
    change _ ≤ rank M X - A.card + (rank M Y - A.card)
    omega

/-- The number of available copies labelled in Y. -/
def supply (D : Finset I) (p : I → E) (Y : Finset E) := (D.filter fun t => p t ∈ Y).card

/-- Once the label rank tests hold, allocate copies to finish the bases.
Every copy is used exactly once. This statement concerns column labels
and leaves the realization in the prescribed rows to a separate step. -/
theorem allocate (rk : M.eRank = n) (ind : ∀ j, M.Indep (S j)) (D : Finset I) (p : I → E)
    (labels : D.image p ⊆ H) (size : D.card = ∑ j, (n - (S j).card))
    (tests : ∀ Y ⊆ H, (∑ j, (n - rank M ((H \ Y) ∪ S j))) ≤ supply D p Y) :
    ∃ Q : Fin n → Finset I, Partition D Q ∧ ∀ j, Set.InjOn p (Q j) ∧
      Disjoint ((Q j).image p) (S j) ∧ M.IsBase (↑((Q j).image p ∪ S j) : Set E) := by
  have law (j : Fin n) := gainLaw p (ind j)
  have accounting (U : Finset I) (j : Fin n) :
      n - (S j).card = gain M (S j) p U + (n - rank M (U.image p ∪ S j)) := by
    have le : rank M (S j) ≤ rank M (U.image p ∪ S j) := rankMono subset_union_right
    rw [rank_indep.mpr (ind j)] at le
    have := rankBound rk (U.image p ∪ S j)
    unfold gain
    omega
  have hall (U : Finset I) (hu : U ⊆ D) :
      U.card ≤ ∑ j, gain M (S j) p (U ∩ D) := by
    rw [inter_eq_left.mpr hu]
    have sub := (image_mono (f := p) hu).trans labels
    have h := tests (H \ U.image p) sdiff_subset
    rw [Finset.sdiff_sdiff_eq_self sub] at h
    have left : supply D p (H \ U.image p) + U.card ≤ D.card := by
      have sub' : (D.filter fun t => p t ∈ H \ U.image p) ⊆ D \ U := by
        intro t ht
        obtain ⟨hd,hp⟩ := mem_filter.mp ht
        exact mem_sdiff.mpr ⟨hd,fun bad => (mem_sdiff.mp hp).2 (mem_image_of_mem p bad)⟩
      exact (Nat.add_le_add_right (card_le_card sub') _).trans_eq (card_sdiff_add_card_eq_card hu)
    have sum := sum_congr (s₁ := univ) rfl (fun j _ => accounting U j)
    rw [sum_add_distrib,← size] at sum
    omega
  obtain ⟨Q,part,_,tight⟩ := select D (fun _ => D) _ law (fun _ => Subset.rfl) hall
  have le (j : Fin n) (_ : j ∈ (univ : Finset (Fin n))) : (Q j).card ≤ n - (S j).card := by
    rw [accounting (Q j), tight]
    exact Nat.le_add_right _ _
  have eq := (sum_eq_sum_iff_of_le le).mp (part.sum_card.trans size)
  refine ⟨Q,part,fun j => ?_⟩
  have h := tight j
  have lo : rank M (S j) ≤ rank M ((Q j).image p ∪ S j) := rankMono subset_union_right
  rw [rank_indep.mpr (ind j)] at lo
  have sj := eq j (mem_univ _)
  have ub := rankBound rk ((Q j).image p ∪ S j)
  have im : ((Q j).image p).card ≤ (Q j).card := card_image_le
  have uc := card_union_le ((Q j).image p) (S j)
  have rc := rank_le (M := M) (A := (Q j).image p ∪ S j)
  unfold gain at h
  refine ⟨card_image_iff.mp (by omega),card_union_eq_card_add_card.mp (by omega),?_⟩
  apply baseOfSize rk
  · omega
  exact rank_indep.mp (by omega)

end RotaHighGirth.Growing
