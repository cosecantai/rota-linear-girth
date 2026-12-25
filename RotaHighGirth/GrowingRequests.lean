module

public import RotaHighGirth.GrowingPool

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

variable {T : Finset E} {b J : ℕ}

/-- Additional column requests of the chosen labels, beyond the original marks. -/
def additionsAt (T : Finset E) (marked dest : E → Finset (Fin n)) (j : Fin n) :=
  T.filter fun x => j ∈ dest x ∧ j ∉ marked x

omit [DecidableEq E] in
theorem countAdditions (T : Finset E) (marked dest : E → Finset (Fin n))
    {need : E → ℕ} (sz : ∀ x ∈ T, (dest x).card = need x)
    (sub : ∀ x ∈ T, marked x ⊆ dest x) :
    ∑ j, (additionsAt T marked dest j).card = ∑ x ∈ T, (need x - (marked x).card) := by
  unfold additionsAt
  rw [countEdges univ T (fun j x => j ∈ dest x ∧ j ∉ marked x)]
  apply sum_congr rfl
  intro x hx
  have eq : univ.filter (fun j => j ∈ dest x ∧ j ∉ marked x) = dest x \ marked x := by
    ext j
    simp
  rw [eq,card_sdiff_of_subset (sub x hx),sz x hx]

/-- A greedy substitute for rounding fractional flows. Before processing
a label with positive demand, fewer than b columns are full. Even after
discarding those columns we have enough places to fit its entire demand.
Its old marks count for free, including marks in a full column. -/
theorem balanceRequests (T : Finset E) (marked : E → Finset (Fin n)) (need : E → ℕ)
    (fits : ∀ x ∈ T, (marked x).card ≤ need x)
    (gap : ∀ x ∈ T, need x + b ≤ n)
    (total : (∑ x ∈ T, (need x - (marked x).card)) ≤ b*J) :
    ∃ dest : E → Finset (Fin n), (∀ x ∈ T, (dest x).card = need x) ∧
      (∀ x ∈ T, marked x ⊆ dest x) ∧
      (∀ j, (additionsAt T marked dest j).card ≤ J) ∧
      ∑ j, (additionsAt T marked dest j).card = ∑ x ∈ T, (need x - (marked x).card) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨marked,by simp,by simp,by simp [additionsAt],by simp [additionsAt]⟩
  | @insert x T fresh ih =>
    rw [sum_insert fresh] at total
    obtain ⟨dest,sz,sub,cap,cost⟩ := ih (fun y hy => fits y (mem_insert_of_mem hy))
      (fun y hy => gap y (mem_insert_of_mem hy)) (by omega)
    let full := univ.filter fun j => J ≤ (additionsAt T marked dest j).card
    have low := fits x (mem_insert_self ..)
    have high := gap x (mem_insert_self ..)
    have choose : ∃ P : Finset (Fin n), P.card = need x ∧ marked x ⊆ P ∧
        ∀ j ∈ P, j ∉ marked x → j ∉ full := by
      by_cases same : (marked x).card = need x
      · exact ⟨marked x,same,Subset.rfl,fun _ h bad => (bad h).elim⟩
      have used : full.card*J ≤ ∑ j, (additionsAt T marked dest j).card := by
        calc
          _ = ∑ _j ∈ full, J := by simp
          _ ≤ ∑ j ∈ full, (additionsAt T marked dest j).card :=
            sum_le_sum fun j hj => (mem_filter.mp hj).2
          _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
      have thin : full.card < b :=
        Nat.lt_of_mul_lt_mul_right (a := J) (by omega)
      have enough : need x ≤ (marked x ∪ (univ \ full)).card := by
        apply le_trans _ (card_le_card subset_union_right)
        rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
        omega
      obtain ⟨P,hp,inside,size⟩ := exists_subsuperset_card_eq
        (subset_union_left : marked x ⊆ marked x ∪ (univ \ full)) low enough
      exact ⟨P,size,hp,fun j hj no => (mem_sdiff.mp ((mem_union.mp (inside hj)).resolve_left no)).2⟩
    obtain ⟨P,px,contains,free⟩ := choose
    let d (e : E) := if e = x then P else dest e
    have old {e : E} (he : e ∈ T) : d e = dest e := by
      exact ite_eq_right (by rintro rfl; contradiction)
    have sizes (e : E) (he : e ∈ insert x T) : (d e).card = need e := by
      rcases mem_insert.mp he with rfl|ht
      · simpa [d] using px
      rw [old ht,sz _ ht]
    have inc (e : E) (he : e ∈ insert x T) : marked e ⊆ d e := by
      rcases mem_insert.mp he with rfl|ht
      · simpa [d] using contains
      rw [old ht]
      exact sub _ ht
    refine ⟨d,sizes,inc,?_,countAdditions _ _ _ sizes inc⟩
    intro j
    have eq : additionsAt T marked d j = additionsAt T marked dest j :=
      filter_congr fun e he => by rw [old he]
    unfold additionsAt at eq ⊢
    rw [filter_insert,eq]
    split
    next h =>
      have no := free j (by simpa [d] using h.1) h.2
      have lt : (additionsAt T marked dest j).card < J :=
        lt_of_not_ge fun ge => no (mem_filter.mpr ⟨mem_univ _,ge⟩)
      exact (card_insert_le ..).trans lt
    exact cap j

end RotaHighGirth.Growing
