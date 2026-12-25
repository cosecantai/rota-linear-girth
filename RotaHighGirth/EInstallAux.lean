module
public import RotaHighGirth.EInstallPermutation

/-! Install prescribed entries row by row. Route displaced entries through
auxiliary light positions with bounded load in every column. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}

theorem auxiliary (U : Fin n → Finset (Fin n)) (plenty : ∀ i, 2*h ≤ (U i).card)
    (pos : 0 < h) (small : b ≤ h) (load : n*b ≤ h*h) :
    ∃ A : Fin n → Finset (Fin n), (∀ i, A i ⊆ U i ∧ (A i).card = b) ∧
      ∀ j, freq A j ≤ h := by
  have step (S : Finset (Fin n)) : ∃ A : Fin n → Finset (Fin n),
      (∀ i, A i ⊆ U i ∧ (A i).card = if i ∈ S then b else 0) ∧ ∀ j, freq A j ≤ h := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅,by simp,by simp [freq]⟩
    | @insert i S no ih =>
      obtain ⟨A,sub,cap⟩ := ih
      let full := univ.filter fun j => h ≤ freq A j
      have many : full.card ≤ h := by
        have tot : ∑ j, freq A j = ∑ r, (A r).card := by
          unfold freq
          rw [← countEdges]
          simp
        apply Nat.le_of_mul_le_mul_right _ pos
        calc
          full.card*h = ∑ _ ∈ full, h := by simp
          _ ≤ ∑ j ∈ full, freq A j := sum_le_sum fun _ m => (mem_filter.mp m).2
          _ ≤ ∑ j, freq A j := sum_le_sum_of_subset (subset_univ _)
          _ = ∑ r, (A r).card := tot
          _ ≤ ∑ _r : Fin n, b := sum_le_sum fun r _ => by rw [(sub r).2]; split <;> omega
          _ = n*b := by simp
          _ ≤ h*h := load
      have avail : b ≤ (U i \ full).card := by
        have := le_card_sdiff full (U i)
        have := plenty i
        omega
      obtain ⟨T,inside,size⟩ := exists_subset_card_eq avail
      let D r := if r = i then T else A r
      refine ⟨D,?_,?_⟩
      · intro r
        by_cases eq : r = i
        · subst r
          simpa [D,size] using (inside.trans sdiff_subset)
        simpa [D,eq] using sub r
      intro j
      let A' := univ.filter fun r => j ∈ A r
      let D' := univ.filter fun r => j ∈ D r
      have other r (m : r ∈ D') (ne : r ≠ i) : r ∈ A' := by simpa [D',D,A',ne] using m
      change D'.card ≤ h
      by_cases hi : i ∈ D'
      · have hj : j ∈ T := by simpa [D',D] using hi
        have hf := (mem_sdiff.mp (inside hj)).2
        have lt : A'.card < h := lt_of_not_ge fun bad => hf (mem_filter.mpr ⟨mem_univ _,bad⟩)
        have sub' : D' ⊆ insert i A' := fun r m =>
          mem_insert.mpr (or_iff_not_imp_left.mpr (other r m))
        exact (card_le_card sub').trans ((card_insert_le ..).trans lt)
      exact (card_le_card (show D' ⊆ A' from fun r m =>
        other r m (by rintro rfl; exact hi m))).trans (cap j)
  simpa using step univ

theorem reroute (p q a : Finset (Fin n)) (old request : Fin n → E)
    (eq : q.image old = p.image request) (count : q.card = p.card)
    (free : a ⊆ (p ∪ q)ᶜ) (enough : p.card ≤ a.card) :
    ∃ new : Fin n → E,
      univ.image new = univ.image old ∧
      (∀ j ∈ p, new j = request j) ∧
      (∀ j ∈ q \ p, new j ∈ a.image old) ∧
      ∀ j ∉ p ∪ q ∪ a, new j = old j := by
  obtain ⟨u,sub,sz⟩ := exists_subset_card_eq
    ((card_le_card (show p \ q ⊆ p from sdiff_subset)).trans enough)
  let e : ↥(q \ p) ≃ ↥u := Finset.equivOfCardEq ((card_sdiff_comm count).trans sz.symm)
  let d : ↥u ≃ ↥(p \ q) := Finset.equivOfCardEq sz
  let new j := if j ∈ p then request j else if m : j ∈ q \ p then old (e ⟨j,m⟩)
    else if m : j ∈ u then old (d ⟨j,m⟩) else old j
  have fixp j (m : j ∈ p) : new j = request j := by simp [new,m]
  have fixq (v : ↥(q \ p)) : new v = old (e v) := by
    simp only [new,ite_eq_right (mem_sdiff.mp v.property).2,dite_eq_left v.property]
  have fixu (v : ↥u) : new v = old (d v) := by
    have m := mem_compl.mp (free (sub v.property))
    have vp : v.val ∉ p := fun h => m (mem_union_left _ h)
    have vq : v.val ∉ q \ p := fun h => m (mem_union_right _ (mem_sdiff.mp h).1)
    simp only [new,ite_eq_right vp,dite_eq_right vq,dite_eq_left v.property]
  have rest j (m : j ∉ p ∪ q ∪ u) : new j = old j := by
    simp only [mem_union,not_or] at m
    simp [new,m.1.1,m.1.2,m.2]
  refine ⟨new,?_,fixp,fun j m => ?_,fun j m => rest j (fun h =>
    m (union_subset_union (Subset.refl _) sub h))⟩
  · refine Subset.antisymm ?_ ?_
    · apply image_subset_iff.mpr
      intro j _
      by_cases m : j ∈ p
      · rw [fixp _ m]
        exact image_subset_image (subset_univ q) (eq.symm ▸ mem_image_of_mem request m)
      simp only [new,ite_eq_right m]
      split_ifs <;> exact mem_image_of_mem _ (mem_univ _)
    apply image_subset_iff.mpr
    intro j _
    by_cases mq : j ∈ q
    · obtain ⟨k,hk,v⟩ := mem_image.mp (show old j ∈ p.image request by
        rw [← eq]; exact mem_image_of_mem _ mq)
      exact mem_image.mpr ⟨k,mem_univ _,(fixp _ hk).trans v⟩
    by_cases mp : j ∈ p
    · let v : ↥(p \ q) := ⟨j,mem_sdiff.mpr ⟨mp,mq⟩⟩
      exact mem_image.mpr ⟨d.symm v,mem_univ _,by rw [fixu,d.apply_symm_apply]⟩
    by_cases mu : j ∈ u
    · let v : ↥u := ⟨j,mu⟩
      exact mem_image.mpr ⟨e.symm v,mem_univ _,by rw [fixq,e.apply_symm_apply]⟩
    exact mem_image.mpr ⟨j,mem_univ _,rest j (by simp [mp,mq,mu])⟩
  exact mem_image.mpr ⟨e ⟨j,m⟩,sub (e ⟨j,m⟩).property,(fixq ⟨j,m⟩).symm⟩

end RotaHighGirth.Growing.ESpread
