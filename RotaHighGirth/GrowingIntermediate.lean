module

public import RotaHighGirth.GrowingAssign

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

variable {T : Finset E} {s b J : ℕ}

def requested (T : Finset E) (dest : E → Finset (Fin n)) (j : Fin n) :=
  T.filter fun x => j ∈ dest x

theorem PartialRows.labelBatch (h : PartialRows B R S O L) (pos : 0 < n)
    (col : ∀ j, (L j).card ≤ s) (row : ∀ i, (taken L i).card ≤ s)
    (vac : ∀ x ∈ T, ∀ j, x ∉ S j)
    (dest : E → Finset (Fin n)) (size : ∀ x ∈ T, (dest x).card = freq R x)
    (room : ∀ x ∈ T, 2*(s+T.card) ≤ freq R x) :
    ∃ L' O', PartialRows B (fun i => R i \ T) (fun j => S j ∪ requested T dest j) O' L' ∧
      (∀ j, L j ⊆ L' j) ∧ Keeps L O O' ∧
      (∀ j, (L' j).card ≤ s+T.card) ∧ (∀ i, (taken L' i).card ≤ s+T.card) := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨L,O,?_,fun _ => Subset.rfl, fun _ _ _ => rfl,?_,?_⟩
    · simpa [requested] using h
    · simpa using col
    · simpa using row
  | @insert x T fresh ih =>
    rw [card_insert_of_notMem fresh] at room ⊢
    obtain ⟨K,P,g,sub,keep,c,r⟩ := ih
      (fun e he => vac e (mem_insert_of_mem he))
      (fun e he => size e (mem_insert_of_mem he))
      (fun e he => by have := room e (mem_insert_of_mem he); omega)
    have eq : freq (fun i => R i \ T) x = freq R x := by simp [freq,fresh]
    have free (j : Fin n) : x ∉ S j ∪ requested T dest j := by
      simp [vac x (mem_insert_self ..) j,requested,fresh]
    obtain ⟨K',P',done,more,preserved,cc,rr⟩ := g.addLabel (Y := dest x) pos free c r
      (by rw [eq]; have := room x (mem_insert_self ..); omega)
      (by rw [eq]; exact size x (mem_insert_self ..))
    have same (j : Fin n) :
        (if j ∈ dest x then insert x (S j ∪ requested T dest j) else S j ∪ requested T dest j)
        = S j ∪ requested (insert x T) dest j := by
      ext e
      by_cases hit : e = x
      · subst e
        by_cases use : j ∈ dest x <;> simp [requested,use]
      by_cases use : j ∈ dest x <;> simp [requested,use,hit]
    simp_rw [same,← sdiff_insert] at done
    rw [← Nat.add_assoc]
    exact ⟨_,_,done,fun j => (sub j).trans (more j),
      fun j i hi => (preserved j (sub j hi)).trans (keep j hi),cc,rr⟩

/-- Retain all projected intermediate labels in their prescribed columns.
Balance the additional requests while permitting the original supplier
of each intermediate mark to change. -/
theorem PartialRows.intermediate (h : PartialRows B R S O L) (pos : 0 < n)
    (col : ∀ j, (L j).card ≤ s) (row : ∀ i, (taken L i).card ≤ s)
    (vac : ∀ x ∈ T, ∀ j, x ∉ S j)
    (marks : E → Finset (Fin n)) (fits : ∀ x ∈ T, (marks x).card ≤ freq R x)
    (room : ∀ x ∈ T, 2*(s+T.card) ≤ freq R x)
    (gap : ∀ x ∈ T, freq R x + b ≤ n)
    (total : (∑ x ∈ T, (freq R x - (marks x).card)) ≤ b*J) :
    ∃ L' O', ∃ I : Fin n → Finset E, PartialRows B (fun i => R i \ T)
      (fun j => S j ∪ (requested T marks j ∪ I j)) O' L' ∧
      (∀ j, L j ⊆ L' j) ∧ Keeps L O O' ∧
      (∀ j, (L' j).card ≤ s+T.card) ∧ (∀ i, (taken L' i).card ≤ s+T.card) ∧
      (∀ j, I j ⊆ T ∧ Disjoint (requested T marks j) (I j) ∧ (I j).card ≤ J) ∧
      ∑ j, (I j).card = ∑ x ∈ T, (freq R x - (marks x).card) := by
  obtain ⟨dest,sz,sub,cap,cost⟩ := balanceRequests T marks (freq R) fits gap total
  obtain ⟨J',P',part,lock,keep,c,r⟩ := h.labelBatch pos col row vac dest sz room
  have same (j : Fin n) :
      requested T dest j = requested T marks j ∪ additionsAt T marks dest j := by
    ext x
    simp only [requested,additionsAt,mem_union,mem_filter]
    by_cases hx : x ∈ T
    · have := sub x hx
      by_cases hj : j ∈ marks x
      · simp [hx,hj,this hj]
      simp [hx,hj]
    simp [hx]
  simp_rw [same] at part
  refine ⟨_,_,_,part,lock,keep,c,r,?_,cost⟩
  exact fun j => ⟨filter_subset ..,disjoint_left.mpr fun x hx hy =>
    (mem_filter.mp hy).2.2 (mem_filter.mp hx).2,cap j⟩

end RotaHighGirth.Growing
