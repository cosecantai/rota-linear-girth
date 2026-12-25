module

public import RotaHighGirth.Grid
public import Mathlib.Logic.Equiv.Basic

/-! Place high-multiplicity labels into protected cells before repairing
the other columns. Each original request is a label and a column. -/

@[expose] public section
namespace RotaHighGirth.Growing
open Finset
variable {E : Type*} [DecidableEq E] {n k : ℕ}
variable {B : Fin n → Finset E} {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

/-- Match the rows using e to as many columns as there are such rows,
including all the previously occupied columns for e. We can even avoid
every old lock, before releasing the old copies of e. -/
private theorem matchSlots (S : Finset (Fin n)) (orig : Fin n → Fin n)
    (bounds : ∀ j, (L j).card ≤ k) (limit : ∀ i, (univ.filter fun j => i ∈ L j).card ≤ k)
    (room : 2*k ≤ S.card) :
    ∃ f : Fin n → Fin n, Set.InjOn f ↑S ∧ (∀ i ∈ S, i ∉ L (f i)) ∧
      S.image orig ⊆ S.image f := by
  obtain ⟨T,includeT,_,size⟩ := exists_subsuperset_card_eq
    (subset_univ (S.image orig)) card_image_le (card_le_card (subset_univ S))
  let ok (i : ↥S) := T \ (univ.filter fun j => i.val ∈ L j)
  have hall (X : Finset ↥S) : X.card ≤ (X.biUnion ok).card := by
    by_cases small : X.card ≤ k
    · rcases X.eq_empty_or_nonempty with rfl | ⟨i,hi⟩
      · simp
      have low : T.card ≤ (ok i).card + (univ.filter fun j => i.val ∈ L j).card :=
        card_le_card_sdiff_add_card
      have lim := limit i.val
      have sub : ok i ⊆ X.biUnion ok := fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩
      exact le_trans (by omega) (card_le_card sub)
    have all : T ⊆ X.biUnion ok := by
      intro j hj
      by_contra missing
      have sub : X.image Subtype.val ⊆ L j := by
        intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        by_contra off
        exact missing (mem_biUnion.mpr ⟨i, hi, mem_sdiff.mpr
          ⟨hj, fun bad => off (mem_filter.mp bad).2⟩⟩)
      have le := (card_le_card sub).trans (bounds j)
      rw [card_image_of_injective _ Subtype.coe_injective] at le
      exact small le
    apply le_trans _ (card_le_card all)
    rw [size, ← Fintype.card_coe S]
    exact card_le_univ X
  obtain ⟨g,inj,inside⟩ := (all_card_le_biUnion_card_iff_existsInjective' ok).mp hall
  let f (i : Fin n) := if hi : i ∈ S then g ⟨i,hi⟩ else orig i
  have onS (i : Fin n) (hi : i ∈ S) : f i = g ⟨i,hi⟩ := dite_eq_left hi
  have injS : Set.InjOn f S := by
    intro i hi l hl eq
    rw [onS i hi,onS l hl] at eq
    exact congrArg Subtype.val (inj eq)
  refine ⟨f,injS,?_,?_⟩
  · intro i hi mem
    rw [onS i hi] at mem
    exact (mem_sdiff.mp (inside ⟨i,hi⟩)).2 (mem_filter.mpr ⟨mem_univ _,mem⟩)
  have full : S.image f = T := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro i hi
      rw [onS i hi]
      exact (mem_sdiff.mp (inside ⟨i,hi⟩)).1
    rw [card_image_iff.mpr injS,size]
  rwa [full]

/-- Rearrange a single label using row permutations. The new arrangement
locks every occurrence of that label and retains every other locked cell. -/
private theorem placeOne (rows : ∀ i, univ.image (fun j => O j i) = B i)
    (size : ∀ i, (B i).card = n) (bounds : ∀ j, (L j).card ≤ k)
    (limit : ∀ i, (univ.filter fun j => i ∈ L j).card ≤ k)
    (inj : ∀ j, Set.InjOn (O j) ↑(L j)) (e : E) (room : 2*k ≤ freq B e) :
    ∃ (P : Fin n → Fin n → E) (J : Fin n → Finset (Fin n)),
      (∀ i, univ.image (fun j => P j i) = B i) ∧
      (∀ j, (J j).card ≤ k+1) ∧
      (∀ i, (univ.filter fun j => i ∈ J j).card ≤ k+1) ∧
      (∀ j, Set.InjOn (P j) ↑(J j)) ∧
      (∀ j i, P j i = e → i ∈ J j) ∧
      (∀ j, (L j).image (O j) ⊆ (J j).image (P j)) ∧
      (∀ j i, i ∈ L j → O j i ≠ e → i ∈ J j ∧ P j i = O j i) := by
  let S := univ.filter fun i => e ∈ B i
  have unique (i : Fin n) : Set.InjOn (fun j => O j i) (univ : Finset (Fin n)) :=
    card_image_iff.mp (by rw [rows, size, card_univ, Fintype.card_fin])
  have has (i : Fin n) : ∃ j, i ∈ S → O j i = e := by
    by_cases hi : i ∈ S
    · have mem := (mem_filter.mp hi).2
      rw [← rows i] at mem
      obtain ⟨j,_,eq⟩ := mem_image.mp mem
      exact ⟨j,fun _ => eq⟩
    exact ⟨i,fun h => (hi h).elim⟩
  choose orig hOrig using has
  have origin (j i : Fin n) (eq : O j i = e) : i ∈ S ∧ j = orig i := by
    have hi : i ∈ S := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      rw [← rows i]
      exact mem_image.mpr ⟨j, mem_univ _,eq⟩
    exact ⟨hi,unique i (mem_univ _) (mem_univ _) (eq.trans (hOrig i hi).symm)⟩
  obtain ⟨f,df,free,cover⟩ := matchSlots S orig bounds limit room
  let swap (i : Fin n) : Equiv.Perm (Fin n) :=
    if i ∈ S then Equiv.swap (orig i) (f i) else Equiv.refl _
  let P (j i : Fin n) := O (swap i j) i
  let J (j : Fin n) := ((L j).filter fun i => O j i ≠ e) ∪ (S.filter fun i => f i = j)
  have row (i : Fin n) : univ.image (fun j => P j i) = B i := by
    change univ.image ((fun j => O j i) ∘ swap i) = B i
    rw [image_comp, image_univ_of_surjective (swap i).surjective, rows]
  have fixed (j i : Fin n) (hi : i ∈ L j) (ne : O j i ≠ e) : P j i = O j i := by
    by_cases use : i ∈ S
    · have left : j ≠ orig i := by rintro rfl; exact ne (hOrig i use)
      have right : j ≠ f i := by rintro rfl; exact free i use hi
      simp [P,swap,use,Equiv.swap_apply_of_ne_of_ne left right]
    simp [P,swap,use]
  have atDest (i : Fin n) (hi : i ∈ S) : P (f i) i = e := by
    simp [P,swap,hi,hOrig i hi]
  have only (j i : Fin n) (hit : P j i = e) : i ∈ S ∧ f i = j := by
    have hi := (origin (swap i j) i hit).1
    refine ⟨hi,(swap i).injective ?_⟩
    exact unique i (mem_univ _) (mem_univ _) ((atDest i hi).trans hit.symm)
  have put (i : Fin n) (hi : i ∈ S) : i ∈ J (f i) :=
    mem_union_right _ (mem_filter.mpr ⟨hi,rfl⟩)
  have old (j i : Fin n) (hi : i ∈ L j) (ne : O j i ≠ e) :
      i ∈ J j ∧ P j i = O j i :=
    ⟨mem_union_left _ (mem_filter.mpr ⟨hi,ne⟩),fixed j i hi ne⟩
  refine ⟨P,J,row,?_,?_,?_,?_,?_,old⟩
  · intro j
    have h : (S.filter fun i => f i = j).card ≤ 1 := by
      apply card_le_one.mpr
      intro a ha b hb
      obtain ⟨as',af⟩ := mem_filter.mp ha
      obtain ⟨bs,bf⟩ := mem_filter.mp hb
      exact df as' bs (af.trans bf.symm)
    exact (card_union_le _ _).trans (Nat.add_le_add
      ((card_filter_le _ _).trans (bounds j)) h)
  · intro i
    have sub : (univ.filter fun j => i ∈ J j) ⊆
        insert (f i) (univ.filter fun j => i ∈ L j) := by
      intro j hj
      rcases mem_union.mp (mem_filter.mp hj).2 with h|h
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).1⟩)
      exact mem_insert.mpr (Or.inl (mem_filter.mp h).2.symm)
    exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (limit i) _))
  · intro j a ha b hb eq
    by_cases hit : P j b = e
    · have h₁ := only j a (eq.trans hit)
      have h₂ := only j b hit
      exact df h₁.1 h₂.1 (h₁.2.trans h₂.2.symm)
    have unchanged (i : Fin n) (hi : i ∈ J j) (ne : P j i ≠ e) :
        i ∈ L j ∧ P j i = O j i := by
      rcases mem_union.mp hi with h|h
      · have m := mem_filter.mp h
        exact ⟨m.1,fixed j i m.1 m.2⟩
      obtain ⟨hs,rfl⟩ := mem_filter.mp h
      exact (ne (atDest i hs)).elim
    obtain ⟨la,ea⟩ := unchanged a ha (fun h => hit (eq.symm.trans h))
    obtain ⟨lb,eb⟩ := unchanged b hb hit
    exact inj j la lb (ea.symm.trans (eq.trans eb))
  · intro j i eq
    obtain ⟨hi,rfl⟩ := only j i eq
    exact put i hi
  · intro j y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    by_cases eq : O j i = e
    · obtain ⟨hs,hj⟩ := origin j i eq
      have here : j ∈ S.image orig := mem_image.mpr ⟨i,hs,hj.symm⟩
      obtain ⟨a,ha,rfl⟩ := mem_image.mp (cover here)
      exact mem_image.mpr ⟨a,put a ha,(atDest a ha).trans eq.symm⟩
    exact mem_image.mpr ⟨i,old j i hi eq⟩

/-- Protect all occurrences of a small set of frequent labels. Every
previously requested label stays in its requested column, though its
supplying row can change. The remaining cells are free to be repaired. -/
theorem lockHeavy (rows : ∀ i, univ.image (fun j => O j i) = B i)
    (size : ∀ i, (B i).card = n) (bounds : ∀ j, (L j).card ≤ k)
    (limit : ∀ i, (univ.filter fun j => i ∈ L j).card ≤ k)
    (inj : ∀ j, Set.InjOn (O j) ↑(L j)) (wide : 1000*k ≤ n)
    (H : Finset E) (small : 100*H.card ≤ n) (heavy : ∀ e ∈ H, 9*n < 20*freq B e) :
    ∃ (P : Fin n → Fin n → E) (J : Fin n → Finset (Fin n)),
      (∀ i, univ.image (fun j => P j i) = B i) ∧
      (∀ j, (J j).card ≤ k+H.card) ∧
      (∀ i, (univ.filter fun j => i ∈ J j).card ≤ k+H.card) ∧
      (∀ j, Set.InjOn (P j) ↑(J j)) ∧
      (∀ j i, P j i ∈ H → i ∈ J j) ∧
      ∀ j, (L j).image (O j) ⊆ (J j).image (P j) := by
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨O,L,rows,bounds,limit,inj,fun _ _ he => (notMem_empty _ he).elim,
      fun _ => Subset.refl _⟩
  | @insert e H fresh ih =>
    rw [card_insert_of_notMem fresh] at small ⊢
    have he := heavy e (mem_insert_self _ _)
    obtain ⟨Q,I,rq,bc,br,iq,protectedQ,req⟩ :=
      ih (by omega) (fun x hx => heavy x (mem_insert_of_mem hx))
    have room : 2*(k+H.card) ≤ freq B e := by omega
    obtain ⟨P,J,rp,cj,ri,ip,mark,keep,old⟩ := placeOne rq size bc br iq e room
    rw [← Nat.add_assoc]
    refine ⟨P,J,rp,cj,ri,ip,?_,fun j => (req j).trans (keep j)⟩
    intro j i hit
    rcases mem_insert.mp hit with eq|prev
    · exact mark j i eq
    have mem : P j i ∈ univ.image (fun t => Q t i) := by
      rw [rq, ← rp]
      exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    obtain ⟨t,ht,eq⟩ := mem_image.mp mem
    have held : Q t i ∈ H := eq.symm ▸ prev
    have ok := old t i (protectedQ t i held) (fun h => fresh (h ▸ held))
    have unique : Set.InjOn (fun l => P l i) (univ : Finset (Fin n)) :=
      card_image_iff.mp (by rw [rp,size,card_univ,Fintype.card_fin])
    have eqt : t = j := unique ht (mem_univ _) (ok.2.trans eq)
    exact eqt ▸ ok.1

end RotaHighGirth.Growing
