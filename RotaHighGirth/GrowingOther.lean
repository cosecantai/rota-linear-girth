module
public import RotaHighGirth.GrowingSpecial
public import RotaHighGirth.GrowingExceptionalData

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H T W G Y : Finset E} {X : Finset (Fin n)} {i₀ : Fin n} {b : ℕ}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

/-- A reduction of the free inventory in at most X rows can remove at
most |X| copies of any one label. -/
theorem freqLoss {e : E} (sub : ∀ i ∉ X, e ∈ B i → e ∈ R i) :
    freq B e ≤ freq R e + X.card := by
  unfold freq
  refine le_trans (card_le_card ?_) (card_union_le _ X)
  intro i hi
  by_cases hx : i ∈ X
  · exact mem_union_right _ hx
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, sub i hx (mem_filter.mp hi).2⟩)

theorem PartialRows.finishOthers (h : PartialRows B R S O L) (X : Finset (Fin n))
    {a b : ℕ} (col : ∀ j, (S j).card ≤ a)
    (few : ∀ i ∈ X, ∀ x ∈ R i, freq S x ≤ b)
    (room : ∀ i ∈ X, a+b+2*X.card ≤ (R i).card) :
    ∃ L' O' S', PartialRows B (fun i => if i ∈ X then ∅ else R i) S' O' L' ∧
      (∀ j, S j ⊆ S' j) ∧ (∀ j, (S' j).card ≤ (S j).card + X.card) := by
  induction X using Finset.induction_on with
  | empty => exact ⟨L,O,S,by simpa,fun _ => Subset.rfl,by simp⟩
  | @insert i D hi ih =>
    simp only [card_insert_of_notMem hi] at room ⊢
    obtain ⟨L₁,O₁,S₁,p,more,bound⟩ :=
      ih (fun j hj => few j (mem_insert_of_mem hj)) (fun j hj => by
        have := room j (mem_insert_of_mem hj)
        omega)
    have low (x : E) (hx : x ∈ (if i ∈ D then ∅ else R i : Finset E)) :
        freq S₁ x ≤ b+D.card := by
      rw [ite_eq_right hi] at hx
      have a₁ := few i (mem_insert_self ..) x hx
      have a₂ := h.frequencies x
      have a₃ := p.frequencies x
      have a₄ := freqLoss (B := R) (X := D) (e := x)
        (R := fun j => if j ∈ D then ∅ else R j) (fun j hj => by simp [hj])
      omega
    obtain ⟨f,pf⟩ := p.plan (a := a+D.card) i (fun j => (bound j).trans (Nat.add_le_add (col j) (le_refl _)))
      low (by rw [ite_eq_right hi]; have := room i (mem_insert_self ..); omega)
    obtain ⟨L₂,O₂,S₂,q,_,_,sup,cap,_⟩ := p.install pf
    refine ⟨L₂,O₂,S₂,?_,fun j => (more j).trans (sup j),fun j => by
      have := bound j; have := cap j; omega⟩
    convert q using 1
    funext j
    by_cases hj : j = i <;> simp [hj]

def regularRows (B : Fin n → Finset E) (H : Finset E) (X : Finset (Fin n)) (i : Fin n) :=
  if i ∈ X then ∅ else B i ∩ H

theorem PartialRows.finishSparse (h : PartialRows B R S O L)
    {cap : ℕ} (remaining : ∀ i, R i ∩ H = regularRows B H X i)
    (empty : ∀ i ∈ X, R i = ∅)
    (regular : ∀ i ∉ X, (B i \ H).card ≤ n/10)
    (rare : ∀ i, ∀ e ∈ R i \ H, freq B e ≤ n/100)
    (total : 8*(∑ i, (R i \ H).card) ≤ n*cap) :
    ∃ L' O' S', PartialRows B (regularRows B H X) S' O' L' ∧
      (∀ j, S j ⊆ S' j) ∧ (∀ j, (S' j).card ≤ (S j).card + cap) := by
  have room (i : Fin n) (hi : (R i \ H).Nonempty) :
      (taken L i).card + (R i \ H).card ≤ n/10 := by
    have out : i ∉ X := by
      intro hx
      simp [empty i hx] at hi
    have eq := card_sdiff_add_card_inter (R i) H
    rw [remaining,regularRows,ite_eq_right out] at eq
    have eq' := card_sdiff_add_card_inter (B i) H
    rw [h.bases] at eq'
    have := h.sizes i
    have := regular i out
    omega
  obtain ⟨K,P,A,q,_,_,more,bd⟩ := h.placeSparse (fun i => sdiff_subset) rare room total
  refine ⟨K,P,A,?_,more,bd⟩
  convert q using 1
  funext i
  rw [← remaining]
  ext x
  simp only [mem_sdiff,mem_inter]
  tauto

end RotaHighGirth.Growing
