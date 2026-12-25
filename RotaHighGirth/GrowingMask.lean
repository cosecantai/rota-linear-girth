module
public import RotaHighGirth.GrowingOther

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H T W G Y : Finset E} {X : Finset (Fin n)} {i₀ : Fin n} {b : ℕ}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

/-- Leave an actual cell fixed for a sparse projection mark or an
exceptional row's frequent mark. Intermediate marks specify only columns. -/
def actual (H T : Finset E) (X : Finset (Fin n)) (O : Fin n → Fin n → E)
    (L : Fin n → Finset (Fin n)) (j : Fin n) :=
  (L j).filter fun i => O j i ∉ T ∧ (i ∈ X ∨ O j i ∉ H)

def virtual (H : Finset E) (X : Finset (Fin n)) (O : Fin n → Fin n → E)
    (L : Fin n → Finset (Fin n)) (j : Fin n) :=
  ((L j).filter fun i => i ∉ X).image (O j) ∩ H

def freeRows (B : Fin n → Finset E) (H T : Finset E) (X : Finset (Fin n))
    (O : Fin n → Fin n → E) (L : Fin n → Finset (Fin n)) (i : Fin n) :=
  unplaced B O (actual H T X O L) i \ T

theorem freeRows_mem {x : E} {i : Fin n} :
    x ∈ freeRows B H T X O L i ↔ x ∈ B i ∧ x ∉ T ∧
      ((i ∉ X ∧ x ∈ H) ∨ x ∉ (taken L i).image (fun j => O j i)) := by
  have eq : x ∈ (taken (actual H T X O L) i).image (fun j => O j i) ↔
      x ∈ (taken L i).image (fun j => O j i) ∧ x ∉ T ∧ (i ∈ X ∨ x ∉ H) := by
    simp only [mem_image,mem_taken,actual,mem_filter]
    constructor
    · rintro ⟨j,⟨hj,ok⟩,rfl⟩
      exact ⟨⟨j,hj,rfl⟩,ok⟩
    · rintro ⟨⟨j,hj,rfl⟩,ok⟩
      exact ⟨j,⟨hj,ok⟩,rfl⟩
  simp only [freeRows,unplaced,mem_sdiff,eq]
  tauto

theorem freeRows_sparse (i : Fin n) :
    freeRows B H T X O L i \ H = unplaced B O L i \ (H ∪ T) := by
  ext x
  simp only [mem_sdiff,freeRows_mem,unplaced,mem_union]
  tauto

theorem freeRows_regular (ht : Disjoint H T) {i : Fin n} (hi : i ∉ X) :
    freeRows B H T X O L i ∩ H = B i ∩ H := by
  ext x
  simp only [mem_inter,freeRows_mem]
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,disjoint_left.mp ht h.2,Or.inl ⟨hi,h.2⟩⟩,h.2⟩⟩

theorem Reservation.virtualFreq (p : Reservation M B G O L)
    (sizes : ∀ i, (B i).card = n) (e : E) :
    freq (virtual H X O L) e ≤ freq (regularRows B H X) e := by
  have source (j : Fin n) (hj : e ∈ virtual H X O L j) :
      ∃ i, i ∉ X ∧ O j i = e := by
    obtain ⟨i,hi,hx⟩ := mem_image.mp (mem_inter.mp hj).1
    exact ⟨i,(mem_filter.mp hi).2,hx⟩
  let f (j : Fin n) := if hj : e ∈ virtual H X O L j then (source j hj).choose else j
  have spec (j : Fin n) (hj : e ∈ virtual H X O L j) : f j ∉ X ∧ O j (f j) = e := by
    rw [show f j = (source j hj).choose from dite_eq_left hj]
    exact (source j hj).choose_spec
  apply card_le_card_of_injOn f
  · intro j hj
    have hv := (mem_filter.mp hj).2
    obtain ⟨out,eq⟩ := spec j hv
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [regularRows,ite_eq_right out,← p.row]
    exact mem_inter.mpr ⟨mem_image.mpr ⟨j,mem_univ _,eq⟩,(mem_inter.mp hv).2⟩
  intro j hj l hl he
  have inj : Set.InjOn (fun u => O u (f j)) (univ : Finset (Fin n)) :=
    card_image_iff.mp (by rw [p.row,sizes,card_univ,Fintype.card_fin])
  apply inj (mem_univ j) (mem_univ l)
  exact (spec j (mem_filter.mp hj).2).2.trans (by rw [he]; exact (spec l (mem_filter.mp hl).2).2.symm)

theorem virtualSub (j : Fin n) : virtual H X O L j ⊆ H := inter_subset_right

theorem Reservation.virtualDisjoint (p : Reservation M B G O L) (j : Fin n) :
    Disjoint (virtual H X O L j) G := by
  apply disjoint_left.mpr
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp hx).1
  exact p.outside (mem_filter.mp hi).1

end RotaHighGirth.Growing
