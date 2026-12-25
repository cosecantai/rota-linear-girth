module

public import RotaHighGirth.GrowingProject

/-! Legal swaps of the exceptional row. A forbidden choice that saves a
deletion already belongs to the fixed set, so it certifies that the same
deletion works with every ground-set choice. -/

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid
variable {E : Type*} [DecidableEq E] {M : Matroid E} {s h b : ℕ}
variable {G Z W T P : Finset E} {A : Set E}

/-- Removing forbidden physical labels from the saving choices preserves
any lower bound shared by all saving choices and all legal choices. -/
theorem legalSavingChoices (gW : (W : Set E) ⊆ M.E) (phys : (P : Set E) ⊆ A)
    (good : h ≤ (savingChoices M G Z A W).card) (legal : h ≤ (W \ P).card) :
    h ≤ (savingChoices M G Z A W \ P).card := by
  by_cases hit : ∃ x ∈ savingChoices M G Z A W, x ∈ P
  · obtain ⟨x,hx,hp⟩ := hit
    obtain ⟨_,g,hg,span⟩ := mem_savingChoices.mp hx
    rw [Set.insert_eq_of_mem (show x ∈ (G.erase g : Set E) ∪ A from Or.inr (phys hp))] at span
    apply legal.trans (card_le_card ?_)
    intro y hy
    obtain ⟨hw,np⟩ := mem_sdiff.mp hy
    refine mem_sdiff.mpr ⟨mem_savingChoices.mpr ⟨hw,g,hg,?_⟩,np⟩
    exact span.superset (Set.subset_insert _ _)
      (Set.insert_subset (gW hw) span.subset_ground)
  apply good.trans (card_le_card ?_)
  exact fun x hx => mem_sdiff.mpr ⟨hx,fun hp => hit ⟨x,hx,hp⟩⟩

/-- For a bijective assignment, every target label comes from some partner
slot. At most b partners reject the current entry in the reverse direction. -/
theorem legalPartners (π : Fin s ≃ ↥W) (P : Fin s → Finset E) (i : Fin s)
    (sub : T ⊆ W) (good : h ≤ T.card)
    (blocked : (univ.filter fun j => (π i : E) ∈ P j).card ≤ b) :
    h ≤ (univ.filter fun j => (π j : E) ∈ T ∧ (π i : E) ∉ P j).card + b := by
  let L := univ.filter fun j => (π j : E) ∈ T ∧ (π i : E) ∉ P j
  let R := univ.filter fun j => (π i : E) ∈ P j
  have cover : T ⊆ (L ∪ R).image (fun j => (π j : E)) := by
    intro x hx
    obtain ⟨j,hj⟩ := π.surjective ⟨x,sub hx⟩
    have eq : (π j : E) = x := congrArg Subtype.val hj
    refine mem_image.mpr ⟨j,?_,eq⟩
    by_cases no : (π i : E) ∈ P j
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,no⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq.symm ▸ hx,no⟩)
  exact good.trans ((card_le_card cover).trans (card_image_le.trans
    ((card_union_le L R).trans (Nat.add_le_add_left blocked _))))

/-- Partners allowing a swap legal at both ends, with the incoming label
saving a deletion at slot i. A legal self-swap is included. -/
theorem savingPartners (π : Fin s ≃ ↥W) (P : Fin s → Finset E) (i : Fin s)
    (good : h ≤ (savingChoices M G Z A W \ P i).card)
    (blocked : (univ.filter fun j => (π i : E) ∈ P j).card ≤ b) :
    h ≤ (univ.filter fun j =>
      (π j : E) ∈ savingChoices M G Z A W \ P i ∧ (π i : E) ∉ P j).card + b := by
  apply legalPartners π P i _ good blocked
  exact fun _ hj => (mem_savingChoices.mp (mem_sdiff.mp hj).1).1

/-- Once the chosen label and all fixed entries are included in the
physical and virtual column sets, subsequent placements keep the saving. -/
theorem savingChoicePersists {S V : Finset E} {w : E}
    (choice : w ∈ savingChoices M G Z A W)
    (contains : insert w A ⊆ (↑(S ∪ V) : Set E))
    (ground : (↑(S ∪ V) : Set E) ⊆ M.E) :
    ∃ x ∈ Z, M.Spanning (↑(G.erase x ∪ S ∪ V) : Set E) := by
  obtain ⟨_,x,hx,span⟩ := mem_savingChoices.mp choice
  refine ⟨x,hx,?_⟩
  rw [union_assoc, coe_union]
  refine span.superset ?_ ?_
  · exact Set.insert_subset (Or.inr (contains (Set.mem_insert _ _)))
      (Set.union_subset_union_right _ ((Set.subset_insert _ _).trans contains))
  exact Set.union_subset
    ((Set.subset_union_left.trans (Set.subset_insert _ _)).trans span.subset_ground) ground

end RotaHighGirth.Growing
