module

public import RotaHighGirth.GrowingSlots

/-!
# Placing all occurrences of heavily requested labels

Match the rows supplying a label to a column set containing all requests
for it. Avoiding every group already used in that row keeps the marked
rows distinct within each group.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset

variable {C E K : Type*} [DecidableEq C] [DecidableEq E] [DecidableEq K]
variable {n k U : ℕ} {D : Finset C} {B : Fin n → Finset E} {g : C → K}
variable {L : C → Finset (Fin n)} {O : C → Fin n → E}

omit [DecidableEq C] in
theorem Marked.card_le (marks : Marked B D L O) (e : E) :
    (requests D L O e).card ≤ freq B e := by
  let S := requests D L O e
  have hit (j) (hj : j ∈ S) : ∃ i ∈ L j, O j i = e :=
    mem_image.mp (mem_filter.mp hj).2
  let f (j : S) := (hit j j.property).choose
  have inj : Function.Injective f := by
    intro j l eq
    obtain ⟨hj,ej⟩ := (hit _ j.property).choose_spec
    obtain ⟨hl,el⟩ := (hit _ l.property).choose_spec
    change f j ∈ L j at hj
    change O j (f j) = e at ej
    rw [eq] at hj ej
    exact Subtype.ext (marks.rowInj _ (mem_filter.mp j.property).1 _
      (mem_filter.mp l.property).1 _ hj hl (ej.trans el.symm))
  have inc : univ.image f ⊆ univ.filter fun i => e ∈ B i := by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    obtain ⟨hj,ej⟩ := (hit _ j.property).choose_spec
    exact mem_filter.mpr ⟨mem_univ _,ej ▸ marks.holds _ (mem_filter.mp j.property).1 _ hj⟩
  simpa [card_image_of_injective _ inj,freq,S] using card_le_card inc

private theorem groupedMatch [Nonempty C] (S : Finset (Fin n)) (T : Finset C) (sub : T ⊆ D)
    (bound : T.card ≤ S.card) (width : S.card ≤ D.card)
    (size : ∀ j ∈ D, (block D g j).card ≤ U)
    (col : ∀ j ∈ D, (L j).card ≤ k)
    (row : ∀ i, (D.filter fun j => i ∈ L j).card ≤ k)
    (room : 2*(U*k) ≤ S.card) :
    ∃ f : Fin n → C, Set.InjOn f ↑S ∧ S.image f ⊆ D ∧ T ⊆ S.image f ∧
      ∀ i ∈ S, ∀ j ∈ D, g (f i) = g j → i ∉ L j := by
  obtain ⟨V,inc,vin,num⟩ := exists_subsuperset_card_eq sub bound width
  let bad (i : Fin n) := (D.filter fun j => i ∈ L j).biUnion (block D g)
  have badRow (i) : (bad i).card ≤ U*k := by
    refine card_biUnion_le.trans ((sum_le_sum (fun j hj => size j (mem_filter.mp hj).1)).trans ?_)
    rw [sum_const,Nat.nsmul_eq_mul,Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (row i)
  have badCol (j) (hj : j ∈ D) : ((block D g j).biUnion L).card ≤ U*k := by
    refine card_biUnion_le.trans ((sum_le_sum (fun l hl => col l (mem_filter.mp hl).1)).trans ?_)
    rw [sum_const,Nat.nsmul_eq_mul]
    exact Nat.mul_le_mul_right _ (size j hj)
  let ok (i : S) := V \ bad i.val
  have hall (X : Finset ↥S) : X.card ≤ (X.biUnion ok).card := by
    by_cases small : X.card ≤ U*k
    · obtain rfl|⟨i,hi⟩ := X.eq_empty_or_nonempty
      · simp
      have low : V.card ≤ (ok i).card + (bad i.val).card := card_le_card_sdiff_add_card
      have lim := badRow i.val
      have le : ok i ⊆ X.biUnion ok := fun j hj => mem_biUnion.mpr ⟨i,hi,hj⟩
      exact le_trans (by omega) (card_le_card le)
    have all : V ⊆ X.biUnion ok := by
      intro j hj
      by_contra miss
      have le : X.image Subtype.val ⊆ (block D g j).biUnion L := by
        intro i hi
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
        have fail : j ∈ bad a.val := by
          by_contra good
          exact miss (mem_biUnion.mpr ⟨a,ha,mem_sdiff.mpr ⟨hj,good⟩⟩)
        obtain ⟨l,hl,mem⟩ := mem_biUnion.mp fail
        obtain ⟨ld,il⟩ := mem_filter.mp hl
        exact mem_biUnion.mpr ⟨l,mem_filter.mpr ⟨ld,(mem_filter.mp mem).2.symm⟩,il⟩
      have test := (card_le_card le).trans (badCol _ (vin hj))
      rw [card_image_of_injective _ Subtype.coe_injective] at test
      exact small test
    apply le_trans _ (card_le_card all)
    rw [num,← Fintype.card_coe S]
    exact card_le_univ X
  obtain ⟨m,inj,good⟩ := (all_card_le_biUnion_card_iff_existsInjective' ok).mp hall
  let f (i : Fin n) := if hi : i ∈ S then m ⟨i,hi⟩ else Classical.arbitrary C
  have eq (i) (hi : i ∈ S) : f i = m ⟨i,hi⟩ := dite_eq_left hi
  have fi : Set.InjOn f S := by
    intro i hi l hl same
    rw [eq i hi,eq l hl] at same
    exact congrArg Subtype.val (inj same)
  have full : S.image f = V := by
    apply eq_of_subset_of_card_le
    · apply image_subset_iff.mpr
      intro i hi
      rw [eq i hi]
      exact (mem_sdiff.mp (good ⟨i,hi⟩)).1
    rw [card_image_iff.mpr fi,num]
  refine ⟨f,fi,by rwa [full],by rwa [full],?_⟩
  intro i hi j hj same used
  rw [eq i hi] at same
  have hd := vin (mem_sdiff.mp (good ⟨i,hi⟩)).1
  exact (mem_sdiff.mp (good ⟨i,hi⟩)).2 (mem_biUnion.mpr
    ⟨j,mem_filter.mpr ⟨hj,used⟩,mem_filter.mpr ⟨hd,same⟩⟩)

/-- Assign all occurrences of H. The previously marked entries use
labels outside H. All of their requested columns stay unchanged. -/
theorem assignHeavy [Nonempty C] (marks : Marked B D L O)
    (size : ∀ j ∈ D, (block D g j).card ≤ U)
    (sep : ∀ j ∈ D, ∀ l ∈ D, g j = g l → ∀ i ∈ L j, i ∈ L l → j = l)
    (col : ∀ j ∈ D, (L j).card ≤ k)
    (row : ∀ i, (D.filter fun j => i ∈ L j).card ≤ k)
    (H : Finset E) (req : E → Finset C)
    (fresh : ∀ e ∈ H, requests D L O e = ∅)
    (sub : ∀ e ∈ H, req e ⊆ D)
    (bound : ∀ e ∈ H, (req e).card ≤ freq B e)
    (deg : ∀ e ∈ H, freq B e ≤ D.card)
    (room : ∀ e ∈ H, 2*(U*(k+H.card)) ≤ freq B e) :
    ∃ J : C → Finset (Fin n), ∃ A : C → Fin n → E, Marked B D J A ∧
      (∀ j ∈ D, ∀ l ∈ D, g j = g l → ∀ i ∈ J j, i ∈ J l → j = l) ∧
      (∀ j ∈ D, (J j).card ≤ k+H.card) ∧
      (∀ i, (D.filter fun j => i ∈ J j).card ≤ k+H.card) ∧
      (∀ e ∉ H, requests D J A e = requests D L O e) ∧
      (∀ e ∈ H, req e ⊆ requests D J A e) ∧
      ∀ e ∈ H, ∀ i, e ∈ B i → ∃ j ∈ D, i ∈ J j ∧ A j i = e := by
  induction H using Finset.induction_on with
  | empty =>
    exact ⟨L,O,marks,sep,col,row,fun _ _ => rfl,by simp,by simp⟩
  | @insert e H out ih =>
    have inc : H ⊆ insert e H := subset_insert ..
    have he := mem_insert_self e H
    rw [card_insert_of_notMem out] at room ⊢
    have weak (x) (hx : x ∈ insert e H) : 2*(U*(k+H.card)) ≤ freq B x :=
      (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left U (by omega))).trans (room x hx)
    obtain ⟨I,P,ok,separate,bounds,limit,other,keep,placed⟩ := ih
      (fun x hx => fresh x (inc hx)) (fun x hx => sub x (inc hx))
      (fun x hx => bound x (inc hx)) (fun x hx => deg x (inc hx))
      (fun x hx => weak x (inc hx))
    have empty := (other e out).trans (fresh e he)
    have ne (j) (hj : j ∈ D) (i) (hi : i ∈ I j) : P j i ≠ e := by
      intro eq
      have r : j ∈ requests D I P e :=
        mem_filter.mpr ⟨hj,mem_image.mpr ⟨i,hi,eq⟩⟩
      rw [empty] at r
      exact notMem_empty _ r
    let S := univ.filter fun i => e ∈ B i
    obtain ⟨f,inj,inside,cover,skip⟩ :=
      groupedMatch S (req e) (sub e he) (bound e he) (deg e he)
        size bounds limit (weak e he)
    let J (j : C) := I j ∪ (S.filter fun i => f i = j)
    let A (j : C) (i : Fin n) := if i ∈ I j then P j i else e
    have old (j) (i) (hi : i ∈ I j) : i ∈ J j ∧ A j i = P j i :=
      ⟨mem_union_left _ hi,ite_eq_left hi⟩
    have new (i) (hi : i ∈ S) : f i ∈ D ∧ i ∈ J (f i) ∧ A (f i) i = e := by
      have hd := inside (mem_image_of_mem f hi)
      exact ⟨hd,mem_union_right _ (mem_filter.mpr ⟨hi,rfl⟩),
        ite_eq_right (skip i hi _ hd rfl)⟩
    have cases (j) (hj : j ∈ D) (i) (hi : i ∈ J j) :
        (i ∈ I j ∧ A j i = P j i ∧ A j i ≠ e) ∨
        (i ∈ S ∧ f i = j ∧ A j i = e) := by
      rcases mem_union.mp hi with h|h
      · have same := (old j i h).2
        exact Or.inl ⟨h,same,fun eq => ne j hj i h (same.symm.trans eq)⟩
      obtain ⟨hs,rfl⟩ := mem_filter.mp h
      exact Or.inr ⟨hs,rfl,(new _ hs).2.2⟩
    have changed (x) (diff : x ≠ e) : requests D J A x = requests D I P x := by
      ext j
      constructor
      · intro hj
        obtain ⟨jd,m⟩ := mem_filter.mp hj
        obtain ⟨i,hi,eq⟩ := mem_image.mp m
        rcases cases j jd i hi with ⟨ii,ai,_⟩|⟨_,_,ae⟩
        · exact mem_filter.mpr ⟨jd,mem_image.mpr ⟨i,ii,ai.symm.trans eq⟩⟩
        exact (diff (eq.symm.trans ae)).elim
      intro hj
      obtain ⟨jd,m⟩ := mem_filter.mp hj
      obtain ⟨i,hi,eq⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨jd,mem_image.mpr
        ⟨i,(old _ _ hi).1,(old _ _ hi).2.trans eq⟩⟩
    rw [← Nat.add_assoc]
    refine ⟨J,A,⟨?_,?_,?_⟩,?_,?_,?_,?_,?_,?_⟩
    · intro j hj i hi
      rcases cases j hj i hi with ⟨ii,ai,_⟩|⟨hs,_,ae⟩
      · rw [ai]
        exact ok.holds _ hj _ ii
      rw [ae]
      exact (mem_filter.mp hs).2
    · intro j hj i hi l hl eq
      rcases cases j hj i hi with ⟨ii,ai,di⟩|⟨si,fi,ai⟩ <;>
        rcases cases j hj l hl with ⟨il,al,dl⟩|⟨sl,fl,al⟩
      · exact ok.inj _ hj ii il (ai.symm.trans (eq.trans al))
      · exact (di (eq.trans al)).elim
      · exact (dl (eq.symm.trans ai)).elim
      exact inj si sl (fi.trans fl.symm)
    · intro j hj l hl i hi il eq
      rcases cases j hj i hi with ⟨ij,aj,dj⟩|⟨sj,fj,aj⟩ <;>
        rcases cases l hl i il with ⟨ik,ak,dk⟩|⟨sk,fk,ak⟩
      · exact ok.rowInj _ hj _ hl i ij ik (aj.symm.trans (eq.trans ak))
      · exact (dj (eq.trans ak)).elim
      · exact (dk (eq.symm.trans aj)).elim
      exact fj.symm.trans fk
    · intro j hj l hl same i hi il
      rcases cases j hj i hi with ⟨ij,_,_⟩|⟨sj,fj,_⟩ <;>
        rcases cases l hl i il with ⟨ik,_,_⟩|⟨sk,fk,_⟩
      · exact separate j hj l hl same i ij ik
      · exact (skip i sk j hj ((congrArg g fk).trans same.symm) ij).elim
      · exact (skip i sj l hl ((congrArg g fj).trans same) ik).elim
      exact fj.symm.trans fk
    · intro j hj
      have one : (S.filter fun i => f i = j).card ≤ 1 := by
        apply card_le_one.mpr
        intro a ha b hb
        obtain ⟨sa,fa⟩ := mem_filter.mp ha
        obtain ⟨sb,fb⟩ := mem_filter.mp hb
        exact inj sa sb (fa.trans fb.symm)
      exact (card_union_le ..).trans (Nat.add_le_add (bounds j hj) one)
    · intro i
      have le : (D.filter fun j => i ∈ J j) ⊆ insert (f i) (D.filter fun j => i ∈ I j) := by
        intro j hj
        obtain ⟨jd,ij⟩ := mem_filter.mp hj
        rcases mem_union.mp ij with hi|hi
        · exact mem_insert_of_mem (mem_filter.mpr ⟨jd,hi⟩)
        exact mem_insert.mpr (Or.inl (mem_filter.mp hi).2.symm)
      exact (card_le_card le).trans ((card_insert_le ..).trans (Nat.add_le_add_right (limit i) 1))
    · intro x hx
      rw [changed x (fun eq => hx (mem_insert.mpr (.inl eq)))]
      exact other x (fun m => hx (inc m))
    · intro x hx
      by_cases same : x = e
      · subst x
        intro j hj
        obtain ⟨i,hi,rfl⟩ := mem_image.mp (cover hj)
        exact mem_filter.mpr ⟨(new i hi).1,mem_image.mpr ⟨i,(new i hi).2⟩⟩
      rw [changed x same]
      exact keep x ((mem_insert.mp hx).resolve_left same)
    intro x hx i hi
    rcases mem_insert.mp hx with rfl|mem
    · exact ⟨f i,new i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
    obtain ⟨j,hj,ij,eq⟩ := placed x mem i hi
    exact ⟨j,hj,(old j i ij).1,(old j i ij).2.trans eq⟩

end RotaHighGirth.Growing.Request
