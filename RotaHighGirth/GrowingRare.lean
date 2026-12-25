module

public import RotaHighGirth.GrowingResilient

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

def unplaced (B : Fin n → Finset E) (O : Fin n → Fin n → E)
    (L : Fin n → Finset (Fin n)) (i : Fin n) :=
  B i \ (taken L i).image (fun j => O j i)

theorem rowsFromMask (sizes : ∀ i, (B i).card = n)
    (row : ∀ i, univ.image (fun j => O j i) = B i)
    (inj : ∀ j, Set.InjOn (O j) ↑(L j)) :
    PartialRows B (unplaced B O L) (fun j => (L j).image (O j)) O L := by
  have sub (i : Fin n) : (taken L i).image (fun j => O j i) ⊆ B i :=
    (image_mono _ (subset_univ _)).trans (row i).subset
  refine ⟨fun _ => rfl,inj,?_,?_,sizes⟩
  · intro i
    exact (union_sdiff_of_subset (sub i)).symm
  intro i
  have hi : Set.InjOn (fun j => O j i) (univ : Finset (Fin n)) :=
    card_image_iff.mp (by rw [row,sizes,card_univ,Fintype.card_fin])
  have eq := card_sdiff_add_card_eq_card (sub i)
  rw [card_image_iff.mpr (hi.mono (coe_subset.mpr (subset_univ _))),sizes] at eq
  exact (Nat.add_comm ..).trans eq

/-- Initially the rectangle specifies labels both in H and outside H.
Keep the latter as actual cells and let the former remain virtual. -/
theorem placeRare {c : ℕ} (sizes : ∀ i, (B i).card = n)
    (row : ∀ i, univ.image (fun j => O j i) = B i)
    (inj : ∀ j, Set.InjOn (O j) ↑(L j)) (locks : ∀ j, (L j).card ≤ k)
    (rare : ∀ e ∉ H, freq B e ≤ n - n/100)
    (few : ∀ i, (B i \ H).card ≤ n/100)
    (total : 5*(∑ i, (B i \ H).card) ≤ n*c) :
    ∃ L' O' S, PartialRows B (fun i => B i ∩ H) S O' L' ∧
      (∀ j, (L j).image (O j) \ H ⊆ S j) ∧ (∀ j, (S j).card ≤ k+c) := by
  let A (j : Fin n) := (L j).filter fun i => O j i ∉ H
  let R := unplaced B O A
  let T (i : Fin n) := R i \ H
  have ok : ∀ j, Set.InjOn (O j) ↑(A j) :=
    fun j => (inj j).mono (coe_subset.mpr (filter_subset _ _))
  have h := rowsFromMask sizes row ok
  have subset (i : Fin n) : T i ⊆ B i \ H := sdiff_subset_sdiff sdiff_subset Subset.rfl
  have eq (i : Fin n) : R i \ T i = B i ∩ H := by
    ext x
    constructor
    · intro hx
      obtain ⟨m,nt⟩ := mem_sdiff.mp hx
      exact mem_inter.mpr ⟨(mem_sdiff.mp m).1,by_contra fun no => nt (mem_sdiff.mpr ⟨m,no⟩)⟩
    · intro hx
      obtain ⟨bi,hh⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨bi,?_⟩,fun ht => (mem_sdiff.mp ht).2 hh⟩
      intro inside
      obtain ⟨j,hj,rfl⟩ := mem_image.mp inside
      exact (mem_filter.mp (mem_taken.mp hj)).2 hh
  have room (i : Fin n) (_ : (T i).Nonempty) : (taken A i).card + (T i).card ≤ n/100 := by
    have lost := card_sdiff_add_card_eq_card (show T i ⊆ R i from sdiff_subset)
    rw [eq] at lost
    have rsize : (taken A i).card + (R i).card = n := h.sizes i
    have both := card_sdiff_add_card_inter (B i) H
    rw [sizes] at both
    have := few i
    omega
  let D := (univ.biUnion fun i => B i \ H).filter fun e => n/2 < freq B e
  have cost : n*D.card ≤ 2*(∑ i, (B i \ H).card) := by
    have use (e : E) (he : e ∈ D) : n ≤ 2*freq B e := by
      have := (mem_filter.mp he).2
      omega
    have sum := sum_le_sum use
    rw [sum_const,Nat.nsmul_eq_mul, mul_comm,← mul_sum,← sumFrequency] at sum
    apply sum.trans
    apply Nat.mul_le_mul_left
    apply sum_le_sum
    intro i _
    apply card_le_card
    intro e he
    obtain ⟨hd,hb⟩ := mem_inter.mp he
    obtain ⟨r,_,hbr⟩ := mem_biUnion.mp (mem_filter.mp hd).1
    exact mem_sdiff.mpr ⟨hb,(mem_sdiff.mp hbr).2⟩
  have tot : 3*(∑ i, (T i).card) ≤ n*(c-D.card) := by
    rw [Nat.mul_sub]
    have le := sum_le_sum (s := univ) (fun i _ => card_le_card (subset i))
    omega
  have fits : D.card ≤ c := by
    by_cases hn : n = 0
    · subst n
      simp [D]
    exact Nat.le_of_mul_le_mul_left (by omega : n*D.card ≤ n*c) (by omega)
  obtain ⟨J,P,S,done,_,_,keep,cap⟩ := h.placeWithExceptions (D := D) (T := T)
    (fun _ => sdiff_subset)
    (fun i e he _ => by
      have := rare e (mem_sdiff.mp he).2
      have := room i ⟨e,he⟩
      omega)
    (fun i e he hd => le_of_not_gt (fun gt => hd (mem_filter.mpr
      ⟨mem_biUnion.mpr ⟨i,mem_univ _,subset i he⟩,gt⟩)))
    (fun i ne => by have := room i ne; omega) tot
  refine ⟨J,P,S,?_,?_,?_⟩
  · have replace : (fun i => R i \ T i) = fun i => B i ∩ H := funext eq
    rw [← replace]
    exact done
  · intro j x hx
    obtain ⟨mem,nh⟩ := mem_sdiff.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp mem
    exact keep j (mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,nh⟩,rfl⟩)
  · intro j
    have initial : ((A j).image (O j)).card ≤ k :=
      card_image_le.trans ((card_filter_le ..).trans (locks j))
    have extra : (D ∩ S j).card ≤ D.card := card_le_card inter_subset_left
    have := cap j
    omega

end RotaHighGirth.Growing
