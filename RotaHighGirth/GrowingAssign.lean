module

public import RotaHighGirth.GrowingExtend

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

variable {x : E} {Y : Finset (Fin n)} {s : ℕ}

/-- Assign a single label to its prescribed columns. The particular row
supplying any one of its old projected marks can change. -/
theorem PartialRows.addLabel (h : PartialRows B R S O L) (pos : 0 < n)
    (vac : ∀ j, x ∉ S j)
    (col : ∀ j, (L j).card ≤ s) (row : ∀ i, (taken L i).card ≤ s)
    (space : 2*s ≤ freq R x) (size : Y.card = freq R x) :
    ∃ L' O', PartialRows B (fun i => (R i).erase x)
      (fun j => if j ∈ Y then insert x (S j) else S j) O' L' ∧
      (∀ j, L j ⊆ L' j) ∧ Keeps L O O' ∧
      (∀ j, (L' j).card ≤ s+1) ∧ (∀ i, (taken L' i).card ≤ s+1) := by
  let U := univ.filter fun i => x ∈ R i
  have low (i : Fin n) (_ : i ∈ U) : (Y.filter fun j => i ∈ L j).card ≤ s :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (row i)
  obtain ⟨f,inj,target,free⟩ := avoidSparse U Y L pos size.symm
    (show s+s ≤ U.card by rw [← two_mul]; exact space) (fun j _ => col j) low
  let J (j : Fin n) := U.filter fun i => f i = j
  let P (_ _ : Fin n) := x
  have ij (i j : Fin n) : j ∈ taken J i ↔ i ∈ U ∧ f i = j := by
    simp [J]
  have allowed (j : Fin n) : Disjoint (L j) (J j) := by
    apply disjoint_left.mpr
    intro i hi hj
    obtain ⟨mem,rfl⟩ := mem_filter.mp hj
    exact free i mem hi
  have supply (i : Fin n) : (taken J i).image (fun j => P j i) ⊆ R i := by
    intro a ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ha
    exact (mem_filter.mp ((ij _ _).mp hj).1).2
  have ir (i : Fin n) : (taken J i).card ≤ 1 :=
    card_le_one.mpr fun a ha b hb => ((ij _ _).mp ha).2.symm.trans ((ij _ _).mp hb).2
  have ic (j : Fin n) : (J j).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    obtain ⟨m,p⟩ := mem_filter.mp ha
    obtain ⟨l,q⟩ := mem_filter.mp hb
    exact inj m l (p.trans q.symm)
  have apart (j : Fin n) : Disjoint (S j) ((J j).image (P j)) := by
    apply disjoint_left.mpr
    intro e he hj
    obtain ⟨i,_,rfl⟩ := mem_image.mp hj
    exact vac j he
  obtain ⟨O',done,keep⟩ := h.extend allowed supply
    (fun i _ ha _ hb _ => card_le_one.mp (ir i) _ ha _ hb) apart
    (fun j _ ha _ hb _ => card_le_one.mp (ic j) _ ha _ hb)
  have rows : (fun i => R i \ (taken J i).image (fun j => P j i)) =
      fun i => (R i).erase x := by
    funext i
    ext e
    by_cases m : x ∈ R i
    · have yes : f i ∈ taken J i := (ij _ _).mpr ⟨mem_filter.mpr ⟨mem_univ _,m⟩,rfl⟩
      by_cases eq : e = x
      · subst e
        exact iff_of_false (fun a => (mem_sdiff.mp a).2
          (mem_image_of_mem (fun j => P j i) yes)) (by simp)
      simp [P,eq,Ne.symm eq]
    have none : taken J i = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun _ hj => m (mem_filter.mp ((ij _ _).mp hj).1).2
    simp [none,erase_eq_of_notMem m]
  have cols : (fun j => S j ∪ (J j).image (P j)) =
      fun j => if j ∈ Y then insert x (S j) else S j := by
    funext j
    have eq : j ∈ Y ↔ (J j).Nonempty := by
      rw [← target]
      simp [J,Finset.Nonempty]
    by_cases hj : j ∈ Y
    · have ne := eq.mp hj
      rw [ite_eq_left hj]
      simp [P,image_const ne]
    have empty := not_nonempty_iff_eq_empty.mp (mt eq.mpr hj)
    simp [hj,empty]
  rw [rows,cols] at done
  refine ⟨_,_,done,fun j => subset_union_left,keep,?_,?_⟩
  · exact fun j => (card_union_le ..).trans (Nat.add_le_add (col j) (ic j))
  intro i
  have eq : taken (fun j => L j ∪ J j) i = taken L i ∪ taken J i := by ext j; simp
  rw [eq]
  exact (card_union_le ..).trans (Nat.add_le_add (row i) (ir i))

end RotaHighGirth.Growing
