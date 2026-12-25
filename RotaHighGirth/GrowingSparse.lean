module

public import RotaHighGirth.GrowingPartial

/-!
# Greedy placement of the remaining sparse entries

Charge a separate allowance for each label in D. A placement of such
a label needs only a vacant cell in a column missing the label.
For the other labels, fewer than a third of the columns are full.
-/

@[expose] public section
namespace RotaHighGirth.Growing.PartialRows
open Finset
variable {E : Type*} [DecidableEq E] {n : ℕ} {B R S : Fin n → Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

/-- The row sizes rule out collisions among locked cells in the same row. -/
private theorem lockedInj (h : PartialRows B R S O L) (i : Fin n) :
    Set.InjOn (fun j => O j i) (taken L i) := by
  apply card_image_iff.mp
  apply le_antisymm card_image_le
  have bound := card_union_le ((taken L i).image (fun j => O j i)) (R i)
  rw [← h.row, h.bases] at bound
  have := h.sizes i
  omega

/-- Each column containing e uses a distinct row supplying e. -/
theorem lockedFrequency (h : PartialRows B R S O L) (e : E) : freq S e ≤ freq B e := by
  have source (j : Fin n) (hj : e ∈ S j) : ∃ i ∈ L j, O j i = e := by
    rw [h.col] at hj
    exact mem_image.mp hj
  let f (j : Fin n) := if hj : e ∈ S j then (source j hj).choose else j
  have spec (j : Fin n) (hj : e ∈ S j) : f j ∈ L j ∧ O j (f j) = e := by
    rw [show f j = (source j hj).choose from dite_eq_left hj]
    exact (source j hj).choose_spec
  apply card_le_card_of_injOn f
  · intro j hj
    obtain ⟨lock,entry⟩ := spec j (mem_filter.mp hj).2
    apply mem_filter.mpr
    rw [h.row]
    exact ⟨mem_univ _, mem_union_left _ (mem_image.mpr ⟨j,mem_taken.mpr lock,entry⟩)⟩
  · intro j hj l hl eq
    obtain ⟨lock,entry⟩ := spec j (mem_filter.mp hj).2
    obtain ⟨lock',entry'⟩ := spec l (mem_filter.mp hl).2
    rw [← eq] at lock' entry'
    exact h.lockedInj (f j) (mem_taken.mpr lock) (mem_taken.mpr lock')
      (entry.trans entry'.symm)

/-- Count the occupied cells by columns and the unused entries by rows. -/
theorem lockedTotal (h : PartialRows B R S O L) :
    (∑ j, (S j).card) + ∑ i, (R i).card = n*n := by
  have count : (∑ i, (taken L i).card) = ∑ j, (S j).card := by
    unfold taken
    rw [countEdges]
    apply sum_congr rfl
    intro j _
    rw [filter_mem_eq_inter, univ_inter, h.col, card_image_iff.mpr (h.inj j)]
  rw [← count, ← sum_add_distrib, sum_const_nat (fun i _ => h.sizes i),
    card_univ, Fintype.card_fin]

/-- Place one occurrence in a vacant cell whose column lacks its label. -/
private theorem put (h : PartialRows B R S O L) {i j : Fin n} {e : E}
    (vac : i ∉ L j) (avail : e ∈ R i) (fresh : e ∉ S j) :
    ∃ L' O', PartialRows B (fun r => if r = i then (R i).erase e else R r)
        (fun c => if c = j then insert e (S j) else S c) O' L' ∧
      (∀ c, L c ⊆ L' c) ∧ (∀ c, ∀ r ∈ L c, O' c r = O c r) := by
  let L' (c : Fin n) := if c = j then insert i (L j) else L c
  let O' (c r : Fin n) := if c = j ∧ r = i then e else O c r
  have keep (c : Fin n) (r : Fin n) (hr : r ∈ L c) : O' c r = O c r := by
    apply ite_eq_right
    rintro ⟨rfl,rfl⟩
    exact vac hr
  have col (c : Fin n) :
      (if c = j then insert e (S j) else S c) = (L' c).image (O' c) := by
    have same : (L c).image (O' c) = (L c).image (O c) := image_congr (keep c)
    by_cases hc : c = j
    · subst c
      simp only [L', ite_eq_left rfl, image_insert, same, h.col]
      simp [O']
    simp only [L', ite_eq_right hc, same, h.col]
  have used (r : Fin n) :
      taken L' r = if r = i then insert j (taken L i) else taken L r := by
    ext c
    by_cases hr : r = i
    · subst r
      by_cases hc : c = j <;> simp [L',hc]
    by_cases hc : c = j <;> simp [L',hc,hr]
  refine ⟨L',O',⟨col,?_,?_,?_,h.bases⟩,?_,keep⟩
  · intro c
    apply card_image_iff.mp
    rw [← col]
    have size : (S c).card = (L c).card := by rw [h.col, card_image_iff.mpr (h.inj c)]
    by_cases hc : c = j
    · subst c
      simp [L', fresh, vac, size]
    simp only [L', ite_eq_right hc, size]
  · intro r
    have same : (taken L r).image (fun c => O' c r) =
        (taken L r).image (fun c => O c r) :=
      image_congr fun c hc => keep c r (mem_taken.mp hc)
    rw [h.row,used]
    by_cases hr : r = i
    · subst r
      rw [ite_eq_left rfl, ite_eq_left rfl, image_insert, same, show O' j i = e by simp [O'],
        insert_union, ← union_insert, insert_erase avail]
    simp only [ite_eq_right hr, same]
  · intro r
    rw [used]
    by_cases hr : r = i
    · subst r
      rw [ite_eq_left rfl, ite_eq_left rfl, card_insert_of_notMem (mt mem_taken.mp vac)]
      have := card_erase_add_one avail
      have := h.sizes i
      omega
    simpa only [ite_eq_right hr] using h.sizes r
  · intro c
    by_cases hc : c = j
    · subst c
      exact (show L j ⊆ insert i (L j) from subset_insert ..).trans (by simp [L'])
    simp [L',hc]

/-- Total growth of the column sets equals the number of occurrences
removed from the unassigned pools. -/
private theorem growth (h : PartialRows B R S O L)
    {T S' : Fin n → Finset E} {O' : Fin n → Fin n → E} {L' : Fin n → Finset (Fin n)}
    (sub : ∀ i, T i ⊆ R i) (h' : PartialRows B (fun i => R i \ T i) S' O' L')
    (more : ∀ j, S j ⊆ S' j) :
    ∑ j, ((S' j).card - (S j).card) = ∑ i, (T i).card := by
  have split := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun i _ => card_sdiff_add_card_eq_card (sub i))
  have split' := sum_congr (s₁ := univ) (s₂ := univ) rfl
    (fun j _ => Nat.sub_add_cancel (card_le_card (more j)))
  rw [sum_add_distrib] at split split'
  have := h.lockedTotal
  have := h'.lockedTotal
  omega

/-- With at least one placement still to make, the cap excludes fewer
than a third of all columns. -/
private theorem slot (h : PartialRows B R S O L) {i : Fin n} {e : E}
    {base : Fin n → Finset E} {cap : ℕ}
    (room : (taken L i).card ≤ n/10) (rare : freq B e ≤ n/2)
    (total : 3*(∑ j, ((S j).card - (base j).card)) < n*cap) :
    ∃ j, i ∉ L j ∧ e ∉ S j ∧ (S j).card < (base j).card + cap := by
  let full := univ.filter fun j => (base j).card + cap ≤ (S j).card
  have count : full.card*cap ≤ ∑ j, ((S j).card - (base j).card) := by
    calc
      _ = ∑ _j ∈ full, cap := by simp
      _ ≤ ∑ j ∈ full, ((S j).card - (base j).card) := by
        apply sum_le_sum
        intro j hj
        have bound : (base j).card + cap ≤ (S j).card := (mem_filter.mp hj).2
        omega
      _ ≤ _ := sum_le_sum_of_subset (subset_univ full)
  have few : 3*full.card < n := by
    apply Nat.lt_of_mul_lt_mul_right (a := cap)
    rw [Nat.mul_assoc]
    exact (Nat.mul_le_mul_left 3 count).trans_lt total
  let used := univ.filter fun j => e ∈ S j
  have labels : used.card ≤ n/2 := (h.lockedFrequency e).trans rare
  have left : ((taken L i ∪ used) ∪ full).card < (univ : Finset (Fin n)).card := by
    rw [card_univ, Fintype.card_fin]
    have := card_union_le (taken L i) used
    have := card_union_le (taken L i ∪ used) full
    omega
  obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card left
  simp only [mem_union, mem_taken, used, full, mem_filter, mem_univ, true_and,
    not_or, not_le] at hj
  exact ⟨j,hj.1.1,hj.1.2,hj.2⟩

/-- In each column the exceptional labels D pay for themselves. The
remaining additions are covered by a uniform cap. -/
theorem placeWithExceptions (h : PartialRows B R S O L) {T : Fin n → Finset E}
    {D : Finset E} {cap : ℕ} (sub : ∀ i, T i ⊆ R i)
    (often : ∀ i, ∀ e ∈ T i, e ∈ D →
      (taken L i).card + (T i).card + freq B e ≤ n)
    (low : ∀ i, ∀ e ∈ T i, e ∉ D → freq B e ≤ n/2)
    (room : ∀ i, (T i).Nonempty → (taken L i).card + (T i).card ≤ n/10)
    (total : 3*(∑ i, (T i).card) ≤ n*cap) :
    ∃ L' O' S', PartialRows B (fun i => R i \ T i) S' O' L' ∧
      (∀ j, L j ⊆ L' j) ∧ (∀ j, ∀ i ∈ L j, O' j i = O j i) ∧
      (∀ j, S j ⊆ S' j) ∧ (∀ j, (S' j).card ≤ (S j).card + cap + (D ∩ S' j).card) := by
  by_cases empty : ∀ i, T i = ∅
  · refine ⟨L,O,S,?_,fun _ => Subset.rfl,fun _ _ _ => rfl,fun _ => Subset.rfl,
      fun j => by omega⟩
    simpa only [empty, sdiff_empty] using h
  obtain ⟨i,nonempty⟩ := not_forall.mp empty
  obtain ⟨e,he⟩ := nonempty_iff_ne_empty.mpr nonempty
  let U (r : Fin n) := if r = i then (T i).erase e else T r
  have smaller (r : Fin n) : U r ⊆ T r := by
    by_cases hr : r = i
    · subst r
      exact (show U i = (T i).erase e by simp [U]).subset.trans (erase_subset ..)
    simp [U,hr]
  have strict : (∑ r, (U r).card) < ∑ r, (T r).card := by
    refine sum_lt_sum (fun r _ => card_le_card (smaller r)) ⟨i, mem_univ _, ?_⟩
    simpa only [U,ite_eq_left rfl] using card_erase_lt_of_mem he
  have less : 3*(∑ r, (U r).card) < n*cap := by omega
  have available (r : Fin n) : U r ⊆ R r := (smaller r).trans (sub r)
  obtain ⟨L',O',S',h',locks,old,more,bounds⟩ :=
    placeWithExceptions h available
      (fun r x hx hd => by
        have := often r x (smaller r hx) hd
        have := card_le_card (smaller r)
        omega)
      (fun r x hx => low r x (smaller r hx))
      (fun r ne => (Nat.add_le_add_left (card_le_card (smaller r)) _).trans
        (room r (ne.mono (smaller r)))) less.le
  have room' : (taken L' i).card < (taken L i).card + (T i).card := by
    have := room i ⟨e,he⟩
    have := h.sizes i
    have := h'.sizes i
    have := card_sdiff_add_card_eq_card (available i)
    have drop : (U i).card < (T i).card := by
      simpa only [U,ite_eq_left rfl] using card_erase_lt_of_mem he
    omega
  rw [← h.growth available h' more] at less
  have choose : ∃ j, i ∉ L' j ∧ e ∉ S' j ∧
      (e ∈ D ∨ (S' j).card < (S j).card + cap) := by
    by_cases big : e ∈ D
    · let used := univ.filter fun j => e ∈ S' j
      have labels : used.card ≤ freq B e := h'.lockedFrequency e
      have := often i e he big
      have left : (taken L' i ∪ used).card < (univ : Finset (Fin n)).card := by
        rw [card_univ,Fintype.card_fin]
        have := card_union_le (taken L' i) used
        omega
      obtain ⟨j,_,hj⟩ := exists_mem_notMem_of_card_lt_card left
      simp only [mem_union,mem_taken,used,mem_filter,mem_univ,true_and,not_or] at hj
      exact ⟨j,hj.1,hj.2,Or.inl big⟩
    obtain ⟨j,vac,fresh,slack⟩ := h'.slot (by have := room i ⟨e,he⟩; omega : (taken L' i).card ≤ n/10)
      (low i e he big) less
    exact ⟨j,vac,fresh,Or.inr slack⟩
  obtain ⟨j,vac,fresh,slack⟩ := choose
  have free : e ∈ R i \ U i := mem_sdiff.mpr ⟨sub i he, by simp [U]⟩
  obtain ⟨L'',O'',done,locks',old'⟩ := h'.put vac free fresh
  have rem : (fun r => if r = i then (R i \ U i).erase e else R r \ U r) =
      (fun r => R r \ T r) := by
    funext r
    by_cases hr : r = i
    · subst r
      rw [ite_eq_left rfl, show U i = (T i).erase e by simp [U],
        ← sdiff_insert, insert_erase he]
    simp [U,hr]
  rw [rem] at done
  refine ⟨L'',O'',_,done,fun c => (locks c).trans (locks' c),
    fun c r hr => (old' c r (locks c hr)).trans (old c r hr),?_,?_⟩
  · intro c
    by_cases hc : c = j
    · subst c
      rw [ite_eq_left rfl]
      exact (more j).trans (subset_insert ..)
    simpa only [ite_eq_right hc] using more c
  · intro c
    by_cases hc : c = j
    · subst c
      rw [ite_eq_left rfl, card_insert_of_notMem fresh]
      rcases slack with big|ok
      · have add : D ∩ insert e (S' j) = insert e (D ∩ S' j) := by
          ext x
          by_cases hx : x = e <;> simp [hx,big]
        rw [add,card_insert_of_notMem (fun hx => fresh (mem_inter.mp hx).2)]
        have := bounds j
        omega
      omega
    simpa only [ite_eq_right hc] using bounds c
termination_by ∑ i, (T i).card

/-- Greedily place the selected sparse entries in their prescribed rows,
preserving every locked cell and adding at most cap entries per column. -/
theorem placeSparse (h : PartialRows B R S O L) {T : Fin n → Finset E} {cap : ℕ}
    (sub : ∀ i, T i ⊆ R i) (rare : ∀ i, ∀ e ∈ T i, freq B e ≤ n/100)
    (room : ∀ i, (T i).Nonempty → (taken L i).card + (T i).card ≤ n/10)
    (total : 8*(∑ i, (T i).card) ≤ n*cap) :
    ∃ L' O' S', PartialRows B (fun i => R i \ T i) S' O' L' ∧
      (∀ j, L j ⊆ L' j) ∧ (∀ j, ∀ i ∈ L j, O' j i = O j i) ∧
      (∀ j, S j ⊆ S' j) ∧ (∀ j, (S' j).card ≤ (S j).card + cap) := by
  obtain ⟨J,P,C,part,held,keep,more,bound⟩ := h.placeWithExceptions (D := ∅) sub
    (fun _ _ _ hd => (notMem_empty _ hd).elim)
    (fun i e he _ => by have := rare i e he; omega)
    room (by omega : 3*(∑ i, (T i).card) ≤ n*cap)
  exact ⟨J,P,C,part,held,keep,more,fun j => by simpa using bound j⟩

end RotaHighGirth.Growing.PartialRows
