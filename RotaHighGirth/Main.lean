module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

@[expose] public section

open Finset

namespace RotaHighGirth

/-! Finite switching, double counting and the three-column obstruction.
The structural matroid arguments that supply these bounds are in the paper. -/

/-- Exchange two columns precisely at the selected rows. -/
def switch {R E : Type*} (S : Set R) [DecidablePred (· ∈ S)]
    (A B : R → E) (i : R) : E := if i ∈ S then B i else A i

/-- A path switch preserves the multiset in each row, including copies
of repeated labels. -/
theorem switchPreservesRows {R E : Type*} (S : Set R) [DecidablePred (· ∈ S)]
    (A B : R → E) (i : R) :
    ({switch S A B i, switch S B A i} : Multiset E) = {A i, B i} := by
  by_cases h : i ∈ S
  · simp only [switch, ite_eq_left h]
    exact Multiset.pair_comm _ _
  · simp [switch, h]

/-- The rows of a third path remain unchanged through both transfers
when its rows avoid both sets used for the switches. -/
theorem twoTransfers {R E : Type*} {S T U : Set R}
    [DecidablePred (· ∈ S)] [DecidablePred (· ∈ T)]
    (A B C : R → E) (hs : Disjoint U S) (ht : Disjoint U T) :
    ∀ i ∈ U, switch S A B i = A i ∧ switch T C (switch S B A) i = C i := by
  intro i hi
  simp [switch, Set.disjoint_left.mp hs hi, Set.disjoint_left.mp ht hi]

/-- A pair is absent from at least 240 columns under the stated cap. -/
theorem absentPair {C : Type*} [Fintype C] [DecidableEq C]
    (a b : Finset C) (ha : 2*a.card + 240 ≤ Fintype.card C)
    (hb : 2*b.card + 240 ≤ Fintype.card C) : 240 ≤ (a ∪ b)ᶜ.card := by
  rw [card_compl]
  have := card_union_le a b
  omega

/-- If there are more than n/6 active pairs, some column avoids both
endpoints of more than 40 of them. The two maps need not be injective. -/
theorem manyAbsent {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (a b : I → Finset C) (ha : ∀ i, 2*(a i).card + 240 ≤ Fintype.card C)
    (hb : ∀ i, 2*(b i).card + 240 ≤ Fintype.card C)
    (hI : Fintype.card C < 6*Fintype.card I) :
    ∃ c : C, 40 < (univ.filter fun i => c ∈ (a i ∪ b i)ᶜ).card := by
  classical
  by_contra! bad
  have low : Fintype.card I * 240 ≤ ∑ i, (a i ∪ b i)ᶜ.card := by
    simpa using sum_le_sum (s := (univ : Finset I))
      (fun i _ => absentPair (a i) (b i) (ha i) (hb i))
  have high : (∑ c : C, (univ.filter fun i => c ∈ (a i ∪ b i)ᶜ).card)
      ≤ Fintype.card C * 40 := by
    simpa using sum_le_sum (s := (univ : Finset C)) (fun c _ => bad c)
  simp only [card_filter] at high
  rw [sum_comm] at high
  simp only [← card_filter, filter_mem_eq_inter, univ_inter] at high
  omega

/-- Each of the seven losses in the three-column count can be charged
separately. The losses need not be disjoint. -/
theorem threeColumnCount {n t d k S keep a b c e f g h : ℕ}
    (cover : k*S ≤ keep + a + b + c + e + f + g + h)
    (survive : keep ≤ 2*k*(d+1))
    (firstRows : a ≤ n*(d+1)) (secondRows : b ≤ n*t)
    (endpoint : c ≤ S) (firstFlat : e ≤ k*(d+1))
    (firstColoop : f ≤ S) (secondFlat : g ≤ 2*k*t) (secondColoop : h ≤ S) :
    k*S ≤ 3*S + (n + 3*k)*(d+1) + (n+2*k)*t := by
  nlinarith only [cover, survive, firstRows, secondRows, endpoint, firstFlat,
    firstColoop, secondFlat, secondColoop]

/-- The final three-column count cannot hold with the distances and
number of missing pairs guaranteed after the possible reversal. -/
theorem impossibleCount {n u v w S : ℕ}
    (hn : 242 ≤ n) (hu : n ≤ 6*u) (hv : n ≤ 12*v) (hw : 37 < w)
    (lower : u*v ≤ S + 2*v + u)
    (upper : w*S ≤ 3*S + (n+3*w)*(v+1) + (n+2*w)*u) : False := by
  have h40 : 40 ≤ u := by omega
  have h20 : 20 ≤ v := by omega
  have huv : 0 < u*v := Nat.mul_pos (by omega) (by omega)
  have A : 40*v ≤ u*v := Nat.mul_le_mul_right v h40
  have B : 20*u ≤ u*v := by nlinarith only [Nat.mul_le_mul_left u h20]
  have C : 9*(u*v) ≤ 10*S := by omega
  have E := Nat.mul_le_mul_right (v+1) hu
  have F := Nat.mul_le_mul_right u hv
  have G := Nat.mul_le_mul_left w A
  have H := Nat.mul_le_mul_left w B
  have I := Nat.mul_le_mul_left w h20
  have J := Nat.mul_le_mul_right (u*v) (show 38 ≤ w by omega)
  have K := Nat.mul_le_mul_right (w-3) C
  have rel : (w-3) + 3 = w := by omega
  have eq₁ := congrArg (fun z => z*S) rel
  have eq₂ := congrArg (fun z => z*(u*v)) rel
  nlinarith only [K, eq₁, eq₂, E, F, G, H, I, J, upper, B, huv]

/-- In the normal form supplied by the switching argument, the multiplicity
cap gives a column for which the proposed three-column estimates are
incompatible. The structural reduction is the explicit hypothesis below. -/
theorem obstructionExcluded {I C : Type*} [Fintype I] [Fintype C] [DecidableEq C]
    (a b : I → Finset C) (ha : ∀ i, 2*(a i).card + 240 ≤ Fintype.card C)
    (hb : ∀ i, 2*(b i).card + 240 ≤ Fintype.card C)
    (hI : Fintype.card C < 6*Fintype.card I)
    (reduction : ∀ c : C, 40 < (univ.filter fun i => c ∈ (a i ∪ b i)ᶜ).card →
      ∃ u v w S : ℕ, Fintype.card C ≤ 6*u ∧ Fintype.card C ≤ 12*v ∧
        (univ.filter fun i => c ∈ (a i ∪ b i)ᶜ).card ≤ w+3 ∧
        u*v ≤ S + 2*v + u ∧
        w*S ≤ 3*S + (Fintype.card C+3*w)*(v+1) + (Fintype.card C+2*w)*u)
    (hn : 242 ≤ Fintype.card C) : False := by
  obtain ⟨c, hc⟩ := manyAbsent a b ha hb hI
  obtain ⟨u,v,w,S,hu,hv,hw,hl,hU⟩ := reduction c hc
  exact impossibleCount hn hu hv (by omega) hl hU

end RotaHighGirth
