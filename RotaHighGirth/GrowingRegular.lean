module
public import RotaHighGirth.GrowingMass

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H T W G Y : Finset E} {X : Finset (Fin n)} {i₀ : Fin n} {b : ℕ}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

theorem regularLoss (B : Fin n → Finset E) (X : Finset (Fin n)) {x : E} (hx : x ∈ H) :
    freq B x ≤ freq (regularRows B H X) x + X.card :=
  freqLoss fun i hi he => by rw [regularRows,ite_eq_right hi]; exact mem_inter.mpr ⟨he,hx⟩

theorem ExceptionalData.regularSize (h : ExceptionalData M B H T W Y X i₀ k b)
    {i : Fin n} (hi : i ∉ X) : (B i \ H).card ≤ n/100 := by
  have a := card_sdiff_add_card_inter (B i \ H) T
  rw [sdiff_sdiff_left] at a
  have := card_le_card (show (B i \ H) ∩ T ⊆ T from inter_subset_right)
  have := h.regular i hi
  have := h.thin
  have := h.large
  omega

theorem ExceptionalData.density (h : ExceptionalData M B H T W Y X i₀ k b)
    (sizes : ∀ i, (B i).card = n) (cap : ∀ j, (S j).card ≤ n/100) :
    DenseRemainder (regularRows B H X) S H := by
  have := h.upper
  have := h.lower
  have := h.large
  have := h.few
  have := h.pos
  have : b ≤ b*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have big (i : Fin n) (hi : i ∉ X) : n - n/100 ≤ (regularRows B H X i).card := by
    rw [regularRows,ite_eq_right hi]
    have := h.regularSize hi
    have := card_sdiff_add_card_inter (B i) H
    have := sizes i
    omega
  refine ⟨?_,by omega,by omega,?_,?_,cap,?_⟩
  · intro i
    unfold regularRows
    split
    · exact empty_subset _
    exact inter_subset_right
  · have many : univ \ X ⊆ univ.filter fun i => (regularRows B H X i).Nonempty := by
      intro i hi
      have := big i (mem_sdiff.mp hi).2
      exact mem_filter.mpr ⟨mem_univ _,card_pos.mp (by omega)⟩
    have := card_le_card many
    have c := card_sdiff_add_card_eq_card (subset_univ X)
    rw [card_univ,Fintype.card_fin] at c
    omega
  · intro i hi
    apply big
    intro hx
    simp [regularRows,hx] at hi
  intro x hx
  have := regularLoss B X hx
  have := h.often x hx
  omega

variable {O₁ : Fin n → Fin n → E} {L₁ : Fin n → Finset (Fin n)}

theorem ExceptionalData.freeLow (h : ExceptionalData M B H T W Y X i₀ k b)
    (p : PartialRows B (freeRows B H T X O L) S O₁ L₁)
    (i : Fin n) (e : E) (he : e ∈ freeRows B H T X O L i) : freq S e ≤ n/100+X.card := by
  by_cases eh : e ∈ H
  · have le : freq B e ≤ freq (freeRows B H T X O L) e + X.card :=
      freqLoss fun j hj hb => freeRows_mem.mpr
        ⟨hb,disjoint_left.mp h.apart eh,Or.inl ⟨hj,eh⟩⟩
    rw [p.frequencies] at le
    omega
  exact (p.lockedFrequency e).trans ((h.rare e eh (freeRows_mem.mp he).2.1).trans
    (Nat.le_add_right ..))

theorem ExceptionalData.rest (h : ExceptionalData M B H T W Y X i₀ k b)
    (p : PartialRows B (fun i => if i = i₀ then ∅ else freeRows B H T X O L i) S O₁ L₁)
    {a : ℕ} (col : ∀ j, (S j).card ≤ a+1)
    (low : ∀ i, ∀ e ∈ freeRows B H T X O L i, freq S e ≤ n/100+X.card+1)
    (room : ∀ i, a+n/100+3*X.card+2 ≤ (freeRows B H T X O L i).card) :
    ∃ L' O' S', PartialRows B (regularRows B H X) S' O' L' ∧
      (∀ j, S j ⊆ S' j) ∧ (∀ j, (S' j).card + 1 ≤
        (S j).card + (X.card + (8*sparseTotal B H T O L/n + 1))) := by
  let U := freeRows B H T X O L
  have count := card_erase_add_one h.special
  obtain ⟨K,P,A,q,more,cap⟩ := p.finishOthers (X.erase i₀) col
    (b := n/100+X.card+1) (fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]; exact low i)
    (fun i hi => by rw [ite_eq_right (mem_erase.mp hi).1]; have := room i; omega)
  let R (i : Fin n) := if i ∈ X then ∅ else U i
  have part : PartialRows B R A P K := by
    convert q using 1
    funext i
    by_cases hi : i = i₀
    · simp [R,hi,h.special]
    simp [R,U,hi]
  have keep (i : Fin n) : R i ∩ H = regularRows B H X i := by
    by_cases hi : i ∈ X
    · simp [R,regularRows,hi]
    simp only [R,U,regularRows,ite_eq_right hi,freeRows_regular h.apart hi]
  have sub (i : Fin n) : R i \ H ⊆ unplaced B O L i \ (H ∪ T) := by
    rw [← freeRows_sparse (X := X)]
    unfold R
    split
    · simp
    exact Subset.rfl
  have rare (i : Fin n) (e : E) (he : e ∈ R i \ H) : freq B e ≤ n/100 := by
    have out := mem_sdiff.mp (sub i he)
    exact h.rare e (fun hh => out.2 (mem_union_left _ hh)) (fun ht => out.2 (mem_union_right _ ht))
  have le : ∑ i, (R i \ H).card ≤ sparseTotal B H T O L :=
    sum_le_sum fun i _ => card_le_card (sub i)
  obtain ⟨L',O',S',final,sup,bd⟩ := part.finishSparse keep (fun i hi => by simp [R,hi])
    (fun i hi => by have := h.regularSize hi; omega) rare
    ((Nat.mul_le_mul_left 8 le).trans (quotientRoom (Fin.pos i₀) _))
  exact ⟨L',O',S',final,fun j => (more j).trans (sup j),fun j => by
    have := cap j; have := bd j; omega⟩

end RotaHighGirth.Growing
