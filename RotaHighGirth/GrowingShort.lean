module

public import RotaHighGirth.GrowingRound

/-!
# Extending precolours supported on a small family of columns

One step fills a prescribed column and covers all saturated labels.
All still-pending incidences are barred in that step. Once no prescribed
column remains, a proper edge colouring fills the rest.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset
variable {E C : Type*} [DecidableEq E] [DecidableEq C] {n h m : ℕ}
variable {B : Fin n → Finset E} {D S : Finset C}

omit [DecidableEq C] in
/-- Deleting a matched column uses at most n incidences of each spread test. -/
theorem SpreadRows.erase (spread : SpreadRows B (m+1)) (f : Fin n → E) :
    SpreadRows (fun i => (B i).erase (f i)) m := by
  intro U small
  dsimp only
  have per (i : Fin n) : (B i \ U).card ≤ ((B i).erase (f i) \ U).card + 1 := by
    have sub : B i \ U ⊆ insert (f i) ((B i).erase (f i) \ U) := by
      intro e he
      obtain ⟨mem,out⟩ := mem_sdiff.mp he
      by_cases hit : e = f i
      · exact mem_insert.mpr (Or.inl hit)
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hit,mem⟩,out⟩)
    exact (card_le_card sub).trans (card_insert_le ..)
  have total := (spread U small).trans (sum_le_sum (s := univ) fun i _ => per i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.add_mul] at total
  omega

omit [DecidableEq C] in
theorem afterRound (col : ∀ e, freq B e ≤ m) (f : Fin n → E) (inside : ∀ i, f i ∈ B i)
    (all : ∀ e, freq B e = m → ∃ i, f i = e) :
    ∀ e, freq (fun i => (B i).erase (f i)) e ≤ m-1 := by
  intro e
  have inc : (univ.filter fun i => e ∈ (B i).erase (f i)) ⊆
      univ.filter fun i => e ∈ B i := by
    intro i hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (mem_filter.mp hi).2).2⟩
  have le := col e
  by_cases hot : freq B e = m
  · obtain ⟨i,hi⟩ := all e hot
    have strict := card_lt_card ((ssubset_iff_of_subset inc).mpr
      ⟨i,mem_filter.mpr ⟨mem_univ _,by rw [← hi]; exact inside i⟩,by simp [hi]⟩)
    unfold freq at hot ⊢
    dsimp only
    omega
  exact (card_le_card inc).trans (by unfold freq at *; omega)

private def future (S : Finset C) (L : C → Finset (Fin n)) (O : C → Fin n → E)
    (i : Fin n) := (S.filter fun j => i ∈ L j).image fun j => O j i

omit [DecidableEq C] in
private theorem futureFreq (L : C → Finset (Fin n)) (O : C → Fin n → E)
    (inj : ∀ j ∈ S, Set.InjOn (O j) (L j)) (e : E) :
    freq (future S L O) e ≤ S.card := by
  let A (j : C) := (L j).filter fun i => O j i = e
  have inc : (univ.filter fun i => e ∈ future S L O i) ⊆ S.biUnion A := by
    intro i hi
    obtain ⟨j,hj,eq⟩ := mem_image.mp (mem_filter.mp hi).2
    obtain ⟨js,ij⟩ := mem_filter.mp hj
    exact mem_biUnion.mpr ⟨j,js,mem_filter.mpr ⟨ij,eq⟩⟩
  have one (j : C) (hj : j ∈ S) : (A j).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi k hk
    obtain ⟨li,ei⟩ := mem_filter.mp hi
    obtain ⟨lk,ek⟩ := mem_filter.mp hk
    exact inj j hj li lk (ei.trans ek.symm)
  exact (card_le_card inc).trans (card_biUnion_le.trans ((sum_le_sum one).trans_eq (by simp)))

/-- Precolours and extra exclusions on the reserved set S. The first
two size bounds hold, for example, when m is near n and S is small. -/
theorem extendShort (D S : Finset C) (incl : S ⊆ D) (width : D.card ≤ n)
    (near : n + S.card ≤ D.card+h)
    (size : ∀ i, (B i).card = D.card) (col : ∀ e, freq B e ≤ D.card)
    (spread : SpreadRows B (8*h+S.card))
    (L : C → Finset (Fin n)) (O : C → Fin n → E) (A : C → Fin n → Finset E)
    (small : ∀ j ∈ S, (L j).card ≤ h)
    (holds : ∀ j ∈ S, ∀ i ∈ L j, O j i ∈ B i)
    (inj : ∀ j ∈ S, Set.InjOn (O j) (L j))
    (rowInj : ∀ j ∈ S, ∀ k ∈ S, ∀ i ∈ L j, i ∈ L k → O j i = O k i → j = k)
    (free : ∀ j ∈ S, ∀ i ∈ L j, O j i ∉ A j i)
    (few : ∀ j ∈ S, ∀ i, (A j i).card + S.card ≤ h)
    (rare : ∀ j ∈ S, ∀ e, D.card ≤ freq B e + S.card → freq (A j) e + S.card ≤ h) :
    ∃ G : C → Fin n → E, (∀ j ∈ D, Function.Injective (G j)) ∧
      (∀ i, D.image (fun j => G j i) = B i) ∧
      (∀ j ∈ S, ∀ i ∈ L j, G j i = O j i) ∧
      ∀ j ∈ S, ∀ i, G j i ∉ A j i := by
  induction S using Finset.induction_on generalizing D B with
  | empty =>
    obtain ⟨F,good,rows⟩ := properGrid B D.card size col
    let e := Fintype.equivFinOfCardEq (α := ↥D) (Fintype.card_coe D)
    let G (j : C) := if hj : j ∈ D then F (e ⟨j,hj⟩) else O j
    have eq (j : C) (hj : j ∈ D) : G j = F (e ⟨j,hj⟩) := dite_eq_left hj
    refine ⟨G,fun j hj => by rw [eq j hj]; exact good _,?_,by simp,by simp⟩
    intro i
    rw [← rows i]
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      exact mem_image.mpr ⟨e ⟨j,hj⟩,mem_univ _,congrFun (eq j hj).symm i⟩
    intro hx
    obtain ⟨k,_,rfl⟩ := mem_image.mp hx
    obtain ⟨⟨j,hj⟩,rfl⟩ := e.surjective k
    exact mem_image.mpr ⟨j,hj,congrFun (eq j hj) i⟩
  | @insert j S out ih =>
    have add := card_insert_of_notMem out
    have js : j ∈ insert j S := mem_insert_self ..
    have jd := incl js
    have sm : S ⊆ insert j S := subset_insert ..
    have sub : S ⊆ D.erase j := by
      intro k hk
      exact mem_erase.mpr ⟨fun eq => out (eq ▸ hk),incl (sm hk)⟩
    have cnt := card_erase_add_one jd
    let F := future S L O
    let avoid (i : Fin n) := F i ∪ A j i
    have vacant (i : Fin n) (hi : i ∈ L j) : O j i ∉ avoid i := by
      intro hit
      obtain ⟨k,hk,eq⟩ := mem_image.mp ((mem_union.mp hit).resolve_right (free j js i hi))
      obtain ⟨ks,ik⟩ := mem_filter.mp hk
      exact out ((rowInj k (sm ks) j js i ik hi eq) ▸ ks)
    have sparse (i : Fin n) : (avoid i).card ≤ h := by
      have le : (F i).card ≤ S.card := card_image_le.trans (card_filter_le ..)
      exact (card_union_le ..).trans (by have := few j js i; omega)
    have light (x : E) (sat : freq B x = D.card) : freq avoid x ≤ h := by
      have le : freq F x ≤ S.card := futureFreq L O (fun k hk => inj k (sm hk)) x
      have other := rare j js x (by omega)
      have cap : freq avoid x ≤ freq F x + freq (A j) x := by
        unfold freq
        apply le_trans _ (card_union_le ..)
        apply card_le_card
        intro i hi
        simpa [avoid] using hi
      omega
    have wide : SpreadRows B (8*h) := fun U hu =>
      (Nat.mul_le_mul_right n (Nat.le_add_right _ _)).trans (spread U hu)
    obtain ⟨f,injf,inside,keep,miss,all⟩ :=
      round (by omega) width (by omega) (by omega) size wide (L j) (O j) avoid
        (small j js) (holds j js) (inj j js) vacant sparse light
    let B' (i : Fin n) := (B i).erase (f i)
    have newSize (i : Fin n) : (B' i).card = (D.erase j).card := by
      have := card_erase_add_one (inside i)
      unfold B'
      have := size i
      omega
    have newCol (e : E) : freq B' e ≤ (D.erase j).card := by
      have := afterRound col f inside all e
      exact this.trans (by omega)
    have newSpread : SpreadRows B' (8*h+S.card) := by
      rw [add,← Nat.add_assoc] at spread
      exact spread.erase f
    have newHolds (k : C) (hk : k ∈ S) (i : Fin n) (hi : i ∈ L k) : O k i ∈ B' i := by
      refine mem_erase.mpr ⟨fun same => miss i (mem_union_left _ ?_),holds k (sm hk) i hi⟩
      exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hk,hi⟩,same⟩
    have newRare (k : C) (hk : k ∈ S) (x : E) (hi : (D.erase j).card ≤ freq B' x + S.card) :
        freq (A k) x + S.card ≤ h := by
      have le : freq B' x ≤ freq B x :=
        card_le_card fun i hm => mem_filter.mpr ⟨mem_univ _,(mem_erase.mp (mem_filter.mp hm).2).2⟩
      have := rare k (sm hk) x (by omega)
      omega
    obtain ⟨G,good,rows,locked,ok⟩ := ih (D.erase j) sub (by omega) (by omega)
      newSize newCol newSpread (fun k hk => small k (sm hk)) newHolds
      (fun k hk => inj k (sm hk)) (fun k hk t ht => rowInj k (sm hk) t (sm ht))
      (fun k hk => free k (sm hk)) (fun k hk i => by have := few k (sm hk) i; omega) newRare
    let H (k : C) := if k = j then f else G k
    refine ⟨H,?_,?_,?_,?_⟩
    · intro k hk
      by_cases eq : k = j
      · simpa [H,eq] using injf
      simpa [H,eq] using good k (mem_erase.mpr ⟨eq,hk⟩)
    · intro i
      have eq : (D.erase j).image (fun k => H k i) = (D.erase j).image (fun k => G k i) := by
        apply image_congr
        intro k hk
        simp [H,(mem_erase.mp hk).1]
      rw [← insert_erase jd,image_insert,eq,rows]
      simpa [H,B'] using insert_erase (inside i)
    · intro k hk i hi
      by_cases eq : k = j
      · subst k
        simpa [H] using keep i hi
      simpa [H,eq] using locked k ((mem_insert.mp hk).resolve_left eq) i hi
    · intro k hk i
      by_cases eq : k = j
      · subst k
        simpa [H] using (show f i ∉ A j i from fun hit => miss i (mem_union_right _ hit))
      simpa [H,eq] using ok k ((mem_insert.mp hk).resolve_left eq) i

end RotaHighGirth.Growing.Request
