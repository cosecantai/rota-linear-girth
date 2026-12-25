module
public import RotaHighGirth.GrowingMask

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H T W G Y : Finset E} {X : Finset (Fin n)} {i₀ : Fin n} {b : ℕ}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

theorem quotientRoom {d : ℕ} (hd : 0 < d) (s : ℕ) : s ≤ d*(s/d+1) := by
  have := Nat.mod_add_div s d
  have := Nat.mod_lt s hd
  rw [Nat.mul_add,Nat.mul_one]
  omega

/-- Carry all projected requests forward. A virtual request still has
a supplier in a regular row. Every extra intermediate request contributes
one unit to the excess outside H. -/
theorem ExceptionalData.prepare (h : ExceptionalData M B H T W Y X i₀ k b)
    (sizes : ∀ i, (B i).card = n) (p : Reservation M B G O L)
    (sub : G ⊆ H) (width : n-rank M G ≤ 3*(b*(k+1))) :
    ∃ L' O' S', ∃ I : Fin n → ℕ,
      PartialRows B (freeRows B H T X O L) S' O' L' ∧
      (∀ j, (S' j).card ≤ n-rank M G+T.card) ∧
      (∀ i, (taken L' i).card ≤ n-rank M G+T.card) ∧
      (∀ j, (L j).image (O j) ⊆ S' j ∪ virtual H X O L j) ∧
      (∀ j, (H ∪ S' j).card = n + projectedExcess H O L j + I j) ∧
      (∀ j, I j ≤ intermediateTotal B T O L/b+1) ∧
      ∑ j, I j = intermediateTotal B T O L := by
  let K := actual H T X O L
  let marks (x : E) := univ.filter fun j => x ∈ (L j).image (O j)
  let R := unplaced B O K
  let S (j : Fin n) := (K j).image (O j)
  have ks (j : Fin n) : K j ⊆ L j := filter_subset _ _
  have h₀ : PartialRows B R S O K :=
    rowsFromMask sizes p.row (fun j => (p.inj j).mono (coe_subset.mpr (ks j)))
  have col (j : Fin n) := (card_le_card (ks j)).trans_eq (p.colSize j)
  have row (i : Fin n) : (taken K i).card ≤ n-rank M G := by
    rw [← p.rowSize i]
    exact card_le_card fun j hj => mem_taken.mpr (ks j (mem_taken.mp hj))
  have vac (x : E) (hx : x ∈ T) (j : Fin n) : x ∉ S j := by
    intro hs
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hs
    exact (mem_filter.mp hi).2.1 hx
  have fr (x : E) (hx : x ∈ T) : freq R x = freq B x := by
    rw [h₀.frequencies,show freq S x = 0 from card_eq_zero.mpr
      (eq_empty_iff_forall_notMem.mpr fun j hj => vac x hx j (mem_filter.mp hj).2),add_zero]
  have fits (x : E) (hx : x ∈ T) : (marks x).card ≤ freq R x := by
    rw [fr x hx]
    exact (rowsFromMask sizes p.row p.inj).lockedFrequency x
  have room (x : E) (hx : x ∈ T) : 2*(n-rank M G+T.card) ≤ freq R x := by
    rw [fr x hx]
    have := h.large
    have := h.thin
    have := h.heavy x hx
    omega
  have eq : ∑ x ∈ T, (freq R x - (marks x).card) = intermediateTotal B T O L := by
    rw [p.intermediateEq sizes T]
    exact sum_congr rfl fun x hx => by rw [fr x hx]
  obtain ⟨L',O',I,part,_,_,cap,count,info,mass⟩ := h₀.intermediate (Fin.pos i₀) col row vac
    marks fits room (fun x hx => by rw [fr x hx]; exact h.gap x hx)
    (eq.le.trans (quotientRoom h.pos _))
  let A (j : Fin n) := S j ∪ (requested T marks j ∪ I j)
  have req (j : Fin n) (x : E) :
      x ∈ requested T marks j ↔ x ∈ T ∧ x ∈ (L j).image (O j) := by
    simp only [requested,marks,mem_filter,mem_univ,true_and]
  have cover (j : Fin n) : (L j).image (O j) ⊆ A j ∪ virtual H X O L j := by
    intro x hx
    by_cases xt : x ∈ T
    · exact mem_union_left _ (mem_union_right _ (mem_union_left _ ((req j x).mpr ⟨xt,hx⟩)))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    by_cases ok : i ∈ X ∨ O j i ∉ H
    · exact mem_union_left _ (mem_union_left _ (mem_image.mpr
        ⟨i,mem_filter.mpr ⟨hi,xt,ok⟩,rfl⟩))
    push Not at ok
    exact mem_union_right _ (mem_inter.mpr
      ⟨mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,ok.1⟩,rfl⟩,ok.2⟩)
  refine ⟨L',O',A,fun j => (I j).card,part,?_,count,cover,?_,
    fun j => (info j).2.2,mass.trans eq⟩
  · intro j
    exact (card_le_card (part.col j).subset).trans (card_image_le.trans (cap j))
  intro j
  have same : H ∪ A j = (H ∪ (L j).image (O j)) ∪ I j := by
    ext x
    have fromS : x ∈ S j → x ∈ (L j).image (O j) := fun hx => image_mono (O j) (ks j) hx
    have fromR : x ∈ requested T marks j → x ∈ (L j).image (O j) :=
      fun hx => ((req j x).mp hx).2
    have fromL (hx : x ∈ (L j).image (O j)) : x ∈ A j ∨ x ∈ H :=
      (mem_union.mp (cover j hx)).imp_right (fun hv => virtualSub j hv)
    simp only [A,mem_union] at fromL ⊢
    tauto
  have dis : Disjoint (H ∪ (L j).image (O j)) (I j) := by
    refine disjoint_right.mpr fun x hx hmem => ?_
    have xt := (info j).1 hx
    rcases mem_union.mp hmem with xh | xl
    · exact disjoint_left.mp h.apart xh xt
    exact disjoint_left.mp (info j).2.1 ((req j x).mpr ⟨xt,xl⟩) hx
  rw [same,card_union_of_disjoint dis,p.unionSize sub]

end RotaHighGirth.Growing
