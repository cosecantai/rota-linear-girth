module
public import RotaHighGirth.FArrangePreserve

/-! Count surviving light entries by rows and charge copies of a given
label to distinct rows that originally contained it. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Arrange
open Finset RotaAllocation RotaRectangular
open scoped Classical
variable {E : Type*} [DecidableEq E] {t n K q : ℕ}
    {D S : Fin t → Finset E} {f : Fin t → E → Fin n} {C : Finset (Fin n)}
    {ρ : Finset E → ℕ} {J : Finset E}


variable {X : Fin t → Fin n → E} {H : Finset E}

theorem retainedSmall (j : Fin n) : (retained X S j).card ≤ t := by
  apply card_image_le.trans
  simpa using card_le_univ (univ.filter fun i => X i j ∉ S i)

theorem retainedRare (pos : 0 < n) (C : Finset (Fin n))
    (row : ∀ i, Function.Injective (X i) ∧ univ.image (X i) = D i)
    (S : Fin t → Finset E) (x : E) :
    (Cᶜ.filter fun j => x ∈ retained X S j).card ≤ (univ.filter fun i => x ∈ D i).card := by
  have : NeZero n := ⟨pos.ne'⟩
  let g i := Function.invFun (X i) x
  apply le_trans _ (card_image_le (f:=g))
  apply card_le_card
  intro j hj
  obtain ⟨i,_,eq⟩ := mem_image.mp (mem_filter.mp hj).2
  refine mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
  · rw [← (row i).2]
    exact mem_image.mpr ⟨j,mem_univ _,eq⟩
  unfold g
  rw [← eq]
  exact Function.leftInverse_invFun (row i).1 j

theorem retainedMany (tp : 0 < t) (sizeC : C.card = 16*K)
    (row : ∀ i, Function.Injective (X i) ∧ univ.image (X i) = D i)
    (column : ∀ j, Function.Injective fun i => X i j)
    (light : ∀ i, 60*K < (D i \ H).card) (few : ∀ i, (S i).card < 2*K) :
    40*t*K < ∑ j ∈ Cᶜ, (retained X S j \ H).card := by
  let good i := Cᶜ.filter fun j => X i j ∉ S i ∧ X i j ∉ H
  have each i : 40*K < (good i).card := by
    have sub : D i \ H ⊆ C.image (X i) ∪ S i ∪ (good i).image (X i) := by
      rw [← (row i).2]
      intro x hx
      obtain ⟨m,h⟩ := mem_sdiff.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp m
      by_cases a : j ∈ C
      · exact mem_union_left _ (mem_union_left _ (mem_image_of_mem _ a))
      by_cases b : X i j ∈ S i
      · exact mem_union_left _ (mem_union_right _ b)
      exact mem_union_right _ (mem_image_of_mem (X i) (mem_filter.mpr ⟨mem_compl.mpr a,b,h⟩))
    have a := (light i).trans_le ((card_le_card sub).trans (card_union_le _ _))
    have b := card_union_le (C.image (X i)) (S i)
    have c : (C.image (X i)).card ≤ C.card := card_image_le
    have d : ((good i).image (X i)).card ≤ (good i).card := card_image_le
    have e := few i
    omega
  have eq j : (retained X S j \ H).card =
      (univ.filter fun i => X i j ∉ S i ∧ X i j ∉ H).card := by
    have seteq : retained X S j \ H =
        (univ.filter fun i => X i j ∉ S i ∧ X i j ∉ H).image fun i => X i j := by
      ext x
      simp only [retained,mem_sdiff,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨⟨i,m,rfl⟩,h⟩
        exact ⟨i,⟨m,h⟩,rfl⟩
      rintro ⟨i,⟨m,h⟩,rfl⟩
      exact ⟨⟨i,m,rfl⟩,h⟩
    rw [seteq,card_image_of_injective _ (column j)]
  have total := sum_lt_sum_of_nonempty (univ_nonempty_iff.mpr ⟨(⟨0,tp⟩ : Fin t)⟩)
    (fun i _ => each i)
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at total
  rw [show 40*t*K = t*(40*K) by ring]
  apply total.trans_eq
  simp only [eq,good,card_filter]
  rw [sum_comm]


end RotaHighGirth.Growing.Arrange
