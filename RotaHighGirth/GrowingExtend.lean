module

public import RotaHighGirth.GrowingConservation
public import RotaHighGirth.GrowingRequests

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

variable {a b : ℕ}

/-- Perfect matching when every vertex on either side has few nonneighbours.
Used in both orientations, for a row of labels and a label across its rows. -/
theorem avoidSparse (X : Finset E) (Y : Finset (Fin n)) (blocked : Fin n → Finset E)
    (pos : 0 < n) (same : X.card = Y.card) (room : a+b ≤ X.card)
    (few : ∀ j ∈ Y, (blocked j).card ≤ a)
    (low : ∀ e ∈ X, (Y.filter fun j => e ∈ blocked j).card ≤ b) :
    ∃ f : E → Fin n, Set.InjOn f X ∧ X.image f = Y ∧ ∀ x ∈ X, x ∉ blocked (f x) := by
  let ok (x : ↥X) := Y \ (Y.filter fun j => x.val ∈ blocked j)
  have hall (Z : Finset ↥X) : Z.card ≤ (Z.biUnion ok).card := by
    by_cases small : Z.card ≤ a
    · rcases Z.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
      · simp
      have sub : ok x ⊆ Z.biUnion ok := fun j hj => mem_biUnion.mpr ⟨x,hx,hj⟩
      have le : Y.card ≤ (ok x).card + (Y.filter fun j => x.val ∈ blocked j).card :=
        card_le_card_sdiff_add_card
      have := low x x.property
      exact le_trans (by omega) (card_le_card sub)
    have all : Y ⊆ Z.biUnion ok := by
      intro j hj
      by_contra out
      have sub : Z.image Subtype.val ⊆ blocked j := by
        intro e he
        obtain ⟨x,hx,rfl⟩ := mem_image.mp he
        by_contra no
        exact out (mem_biUnion.mpr ⟨x,hx,mem_sdiff.mpr
          ⟨hj,fun k => no (mem_filter.mp k).2⟩⟩)
      have le := (card_le_card sub).trans (few j hj)
      rw [card_image_of_injective _ Subtype.coe_injective] at le
      exact small le
    apply le_trans _ (card_le_card all)
    rw [← same,← Fintype.card_coe X]
    exact card_le_univ Z
  obtain ⟨g,inj,inside⟩ := (all_card_le_biUnion_card_iff_existsInjective' ok).mp hall
  let f (x : E) := if h : x ∈ X then g ⟨x,h⟩ else ⟨0,pos⟩
  have atX (x : E) (hx : x ∈ X) : f x = g ⟨x,hx⟩ := dite_eq_left hx
  have one : Set.InjOn f ↑X := by
    intro x hx y hy eq
    rw [atX x hx,atX y hy] at eq
    exact congrArg Subtype.val (inj eq)
  refine ⟨f,one,?_,?_⟩
  · apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro x hx
      rw [atX x hx]
      exact (mem_sdiff.mp (inside ⟨x,hx⟩)).1
    rw [card_image_iff.mpr one,same]
  intro x hx bad
  rw [atX x hx] at bad
  obtain ⟨m,no⟩ := mem_sdiff.mp (inside ⟨x,hx⟩)
  exact no (mem_filter.mpr ⟨m,bad⟩)

variable {P : Fin n → Fin n → E} {J : Fin n → Finset (Fin n)}

/-- Combine disjoint partial arrays, consuming exactly the indicated row
entries. This operation keeps every previously placed cell. -/
theorem PartialRows.extend (h : PartialRows B R S O L)
    (free : ∀ j, Disjoint (L j) (J j))
    (supplied : ∀ i, (taken J i).image (fun j => P j i) ⊆ R i)
    (row : ∀ i, Set.InjOn (fun j => P j i) ↑(taken J i))
    (fresh : ∀ j, Disjoint (S j) ((J j).image (P j)))
    (col : ∀ j, Set.InjOn (P j) ↑(J j)) :
    ∃ O', PartialRows B (fun i => R i \ (taken J i).image (fun j => P j i))
      (fun j => S j ∪ (J j).image (P j)) O' (fun j => L j ∪ J j) ∧ Keeps L O O' := by
  let O' (j i : Fin n) := if i ∈ L j then O j i else P j i
  have keep : Keeps L O O' := fun j i hi => ite_eq_left hi
  have install (j i : Fin n) (hi : i ∈ J j) : O' j i = P j i :=
    ite_eq_right fun hl => disjoint_left.mp (free j) hl hi
  have sets (j : Fin n) : S j ∪ (J j).image (P j) = (L j ∪ J j).image (O' j) := by
    rw [image_union,h.col,image_congr (keep j),image_congr (install j)]
  have masks (i : Fin n) : taken (fun j => L j ∪ J j) i = taken L i ∪ taken J i := by
    ext j
    simp
  refine ⟨O',⟨sets,?_,?_,?_,h.bases⟩,keep⟩
  · intro j
    apply card_image_iff.mp
    rw [← sets,card_union_of_disjoint (fresh j),card_union_of_disjoint (free j),
      h.col,card_image_iff.mpr (h.inj j),card_image_iff.mpr (col j)]
  · intro i
    have old : (taken L i).image (fun j => O' j i) = (taken L i).image (fun j => O j i) :=
      image_congr fun j hj => keep j (mem_taken.mp hj)
    have new : (taken J i).image (fun j => O' j i) = (taken J i).image (fun j => P j i) :=
      image_congr fun j hj => install j i (mem_taken.mp hj)
    rw [masks,image_union,old,new,union_assoc,union_sdiff_of_subset (supplied i),h.row i]
  intro i
  have ds : Disjoint (taken L i) (taken J i) :=
    disjoint_left.mpr fun j hj hj' => disjoint_left.mp (free j) (mem_taken.mp hj) (mem_taken.mp hj')
  rw [masks,card_union_of_disjoint ds]
  have eq := card_sdiff_add_card_eq_card (supplied i)
  rw [card_image_iff.mpr (row i)] at eq
  have := h.sizes i
  omega

end RotaHighGirth.Growing
