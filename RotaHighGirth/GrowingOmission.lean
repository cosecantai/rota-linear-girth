module

public import RotaHighGirth.GrowingSlots
public import RotaHighGirth.GrowingReservation

/-! Fill the columns set aside for joint omissions while retaining requests
in later columns. A label with many requests can be scheduled in full. -/

@[expose] public section
namespace RotaHighGirth.Growing.Request

open Finset
variable {E : Type*} [DecidableEq E] {n h : ℕ}
variable {B : Fin n → Finset E} {D S T : Finset (Fin n)}
variable {L : Fin n → Finset (Fin n)} {O : Fin n → Fin n → E}

private def booked (D : Finset (Fin n)) (L : Fin n → Finset (Fin n))
    (O : Fin n → Fin n → E) (i : Fin n) :=
  (D.filter fun j => i ∈ L j).image fun j => O j i

private theorem bookedBound (marks : Marked B D L O) (x : E) :
    freq (booked D L O) x ≤ (requests D L O x).card := by
  let A (j : Fin n) := (L j).filter fun i => O j i = x
  have sub : (univ.filter fun i => x ∈ booked D L O i) ⊆ (requests D L O x).biUnion A := by
    intro i hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp (mem_filter.mp hi).2
    obtain ⟨jd,ij⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨jd,mem_image.mpr ⟨i,ij,eq⟩⟩,
      mem_filter.mpr ⟨ij,eq⟩⟩
  have one (j : Fin n) (hj : j ∈ requests D L O x) : (A j).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    obtain ⟨li,ei⟩ := mem_filter.mp hi
    obtain ⟨lk,ek⟩ := mem_filter.mp hk
    exact marks.inj j (mem_filter.mp hj).1 li lk (ei.trans ek.symm)
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum one).trans_eq (by simp)))

private theorem nextLarge (e : E) (j : Fin n) (jd : j ∈ D) (f : Fin n → E)
    (inside : ∀ i, f i ∈ B i) (keep : ∀ i ∈ L j, f i = O j i)
    (bound : (requests D L O e).card ≤ 10*h ∨ freq B e ≤ (requests D L O e).card) :
    (requests (D.erase j) L O e).card ≤ 10*h ∨
      freq (fun i => (B i).erase (f i)) e ≤ (requests (D.erase j) L O e).card := by
  have eq : requests (D.erase j) L O e = (requests D L O e).erase j := by
    ext i
    simp only [requests, mem_filter, mem_erase, and_assoc]
  rw [eq]
  rcases bound with lo|hi
  · exact Or.inl ((card_le_card (erase_subset ..)).trans lo)
  right
  have inc : (univ.filter fun i => e ∈ (B i).erase (f i)) ⊆
      univ.filter fun i => e ∈ B i := by
    intro i hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (mem_filter.mp hx).2).2⟩
  by_cases yes : e ∈ (L j).image (O j)
  · obtain ⟨i,hi₀,rfl⟩ := mem_image.mp yes
    have strict := card_lt_card ((ssubset_iff_of_subset inc).mpr ⟨i,mem_filter.mpr
      ⟨mem_univ _,by rw [← keep i hi₀]; exact inside i⟩,by simp [keep i hi₀]⟩)
    have mem : j ∈ requests D L O (O j i) := mem_filter.mpr ⟨jd,mem_image_of_mem (O j) hi₀⟩
    rw [card_erase_of_mem mem]
    unfold freq at hi ⊢
    dsimp only
    omega
  have no : j ∉ requests D L O e := fun h => yes (mem_filter.mp h).2
  rw [erase_eq_of_notMem no]
  exact (card_le_card inc).trans hi

/-- Fill D \ T first. The residual extension only has to preserve the
original label demands C, a subset of the temporary schedule. -/
theorem reservePairs {w : ℕ} (base : T ⊆ D) (width : D.card ≤ n)
    (near : n ≤ T.card+h) (pos : 0 < h)
    (size : ∀ i, (B i).card = D.card) (col : ∀ e, freq B e ≤ D.card)
    (wide : 8*(10*h) ≤ w) (spread : SpreadRows B (w+(D \ T).card))
    (marks : Marked B D L O)
    (cl : ∀ j, (L j).card ≤ 2*h)
    (rw : ∀ i, (univ.filter fun j => i ∈ L j).card ≤ 2*h)
    (bound : ∀ x, (requests D L O x).card ≤ 10*h ∨ freq B x ≤ (requests D L O x).card)
    (C F : Fin n → Finset E) (dem : ∀ j, C j ⊆ (L j).image (O j))
    (few : ∀ j ∈ D \ T, ∀ i, (B i ∩ F j).card ≤ h)
    (rare : ∀ j ∈ D \ T, ∀ e ∈ F j, freq B e < T.card)
    (finish : ∀ A : Fin n → Finset E, Marked A T L O →
      (∀ i, (A i).card = T.card) → (∀ e, freq A e ≤ T.card) → SpreadRows A w →
      ∃ G : Fin n → Fin n → E, (∀ j ∈ T, Function.Injective (G j)) ∧
        (∀ i, T.image (fun j => G j i) = A i) ∧ (∀ j ∈ T, C j ⊆ cols G j)) :
    ∃ G : Fin n → Fin n → E, (∀ j ∈ D, Function.Injective (G j)) ∧
      (∀ i, D.image (fun j => G j i) = B i) ∧ (∀ j ∈ D, C j ⊆ cols G j) ∧
      ∀ j ∈ D \ T, ∀ e ∈ F j, e ∈ cols G j → e ∈ (L j).image (O j) := by
  induction D using Finset.strongInductionOn generalizing B with
  | _ D ih =>
    rcases (D \ T).eq_empty_or_nonempty with empty|⟨j,hj⟩
    · have eq := Subset.antisymm (sdiff_eq_empty_iff_subset.mp empty) base
      subst D
      simp only [sdiff_self] at spread
      obtain ⟨G,inj,row,keep⟩ := finish B marks size col spread
      exact ⟨G,inj,row,keep,by simp⟩
    obtain ⟨jd,out⟩ := mem_sdiff.mp hj
    have small : T ⊆ D.erase j := fun i hi =>
      mem_erase.mpr ⟨by rintro rfl; contradiction, base hi⟩
    have dec := card_erase_add_one jd
    have ct : (D \ T).card = (D.erase j \ T).card + 1 := by
      rw [card_sdiff_of_subset base, card_sdiff_of_subset small]
      have := card_le_card small
      omega
    let A (i : Fin n) := (booked D L O i ∪ (B i ∩ F j)) \ (L j).image (O j)
    have sparse (i : Fin n) : (A i).card ≤ 10*h := by
      have le : (booked D L O i).card ≤ 2*h :=
        card_image_le.trans ((card_le_card (filter_subset_filter _ (subset_univ _))).trans (rw i))
      exact (card_le_card sdiff_subset).trans ((card_union_le ..).trans (by have := few j hj i; omega))
    have light (e : E) (sat : freq B e = D.card) : freq A e ≤ 10*h := by
      by_cases prescribed : e ∈ (L j).image (O j)
      · simp [freq,A,prescribed]
      have no : e ∉ F j := by
        intro hit
        have := rare j hj e hit
        have := card_le_card base
        omega
      have sub : freq A e ≤ freq (booked D L O) e := by
        apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _,(mem_union.mp (mem_sdiff.mp
          (mem_filter.mp hi).2).1).resolve_right (fun h => no (mem_inter.mp h).2)⟩
      refine (sub.trans (bookedBound marks e)).trans ((bound e).resolve_right ?_)
      intro high
      have inc : requests D L O e ⊆ D.erase j := by
        intro a ha
        exact mem_erase.mpr ⟨by rintro rfl; exact prescribed (mem_filter.mp ha).2,
          (mem_filter.mp ha).1⟩
      have := card_le_card inc
      omega
    have thick : SpreadRows B (8*(10*h)) := fun U hu =>
      (Nat.mul_le_mul_right _ (wide.trans (Nat.le_add_right ..))).trans (spread U hu)
    have miss (i : Fin n) (hi : i ∈ L j) : O j i ∉ A i :=
      fun bad => (mem_sdiff.mp bad).2 (mem_image_of_mem (O j) hi)
    have td := card_le_card base
    obtain ⟨f,inj,inside,keep,avoid,all⟩ := round (card_pos.mpr ⟨j,jd⟩)
      width (by omega) (by omega : 0 < 10*h) size thick (L j) (O j) A
      ((cl j).trans (by omega)) (marks.holds j jd) (marks.inj j jd) miss sparse light
    have restrict (i : Fin n) (free : i ∉ L j) : f i ∉ (L j).image (O j) := by
      intro hit
      obtain ⟨a,ha,eq⟩ := mem_image.mp hit
      exact free ((inj ((keep a ha).trans eq)) ▸ ha)
    let B' (i : Fin n) := (B i).erase (f i)
    have fresh : Marked B' (D.erase j) L O := by
      refine ⟨?_,fun l hl => marks.inj l (mem_erase.mp hl).2,
        fun l hl r hr => marks.rowInj l (mem_erase.mp hl).2 r (mem_erase.mp hr).2⟩
      intro l hl i hi
      obtain ⟨ne,ld⟩ := mem_erase.mp hl
      refine mem_erase.mpr ⟨fun eq => ?_,marks.holds l ld i hi⟩
      by_cases ij : i ∈ L j
      · exact ne (marks.rowInj l ld j jd i hi ij (eq.trans (keep i ij)))
      exact avoid i (mem_sdiff.mpr ⟨mem_union_left _ (mem_image.mpr
        ⟨l,mem_filter.mpr ⟨ld,hi⟩,eq⟩),restrict i ij⟩)
    have newSize (i : Fin n) : (B' i).card = (D.erase j).card := by
      have := card_erase_add_one (inside i)
      unfold B'
      have := size i
      omega
    have newCol (e : E) : freq B' e ≤ (D.erase j).card :=
      (afterRound col f inside all e).trans (by omega)
    have newSpread : SpreadRows B' (w+(D.erase j \ T).card) := by
      rw [ct,← Nat.add_assoc] at spread
      exact spread.erase f
    have rem : D.erase j \ T ⊆ D \ T := sdiff_subset_sdiff (erase_subset ..) Subset.rfl
    obtain ⟨G,good,rows,held,omitF⟩ := ih _ (erase_ssubset jd) small (by omega) newSize newCol
      newSpread fresh (fun e => nextLarge e j jd f inside keep (bound e))
      (fun l hl i => (card_le_card (inter_subset_inter_right (erase_subset ..))).trans
        (few l (rem hl) i))
      (fun l hl e he => lt_of_le_of_lt (show freq B' e ≤ freq B e by
        apply card_le_card
        intro i hi
        exact mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_filter.mp hi).2).2⟩) (rare l (rem hl) e he))
    let P (l : Fin n) := if l = j then f else G l
    refine ⟨P,?_,?_,?_,?_⟩
    · intro l hl
      by_cases eq : l = j
      · simpa [P,eq] using inj
      simpa [P,eq] using good l (mem_erase.mpr ⟨eq,hl⟩)
    · intro i
      have eq : (D.erase j).image (fun l => P l i) = (D.erase j).image (fun l => G l i) := by
        apply image_congr
        intro l hl
        simp [P,(mem_erase.mp hl).1]
      rw [← insert_erase jd,image_insert,eq,rows]
      simpa [P,B'] using insert_erase (inside i)
    · intro l hl
      by_cases eq : l = j
      · subst l
        apply (dem j).trans
        intro e he
        obtain ⟨i,hi,rfl⟩ := mem_image.mp he
        exact mem_image.mpr ⟨i,mem_univ _,by simpa [P] using keep i hi⟩
      simpa [cols,P,eq] using held l (mem_erase.mpr ⟨eq,hl⟩)
    · intro l hl e he hit
      by_cases eq : l = j
      · subst l
        obtain ⟨i,_,rfl⟩ := mem_image.mp hit
        simp only [P,ite_true] at he ⊢
        exact by_contra fun no => avoid i (mem_sdiff.mpr
          ⟨mem_union_right _ (mem_inter.mpr ⟨inside i,he⟩),no⟩)
      obtain ⟨ld,ne⟩ := mem_sdiff.mp hl
      exact omitF l (mem_sdiff.mpr ⟨mem_erase.mpr ⟨eq,ld⟩,ne⟩) e he
        (by simpa [P,cols,eq] using hit)

end RotaHighGirth.Growing.Request
