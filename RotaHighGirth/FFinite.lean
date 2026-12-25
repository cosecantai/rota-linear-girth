module
public import RotaHighGirth.FConcentrated
public import RotaHighGirth.GrowingLowSpread

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation RotaSmallExcess
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n m t N : ℕ}
variable {B : Fin n → Finset E} {H : Finset E}


variable {k : ℕ}

/-- Work on the finite subtype of used labels. Every reference set, even one
containing unused labels, pulls back to a set with the same row departures. -/
theorem finiteLabels (nn : 0 < n) (rk : M.eRank = n)
    (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k) (H : Finset E) :
    let V := univ.biUnion B
    ∃ (P : Matroid ↥V) (A : Fin n → Finset ↥V) (U : Finset ↥V),
      P.eRank = n ∧ (∀ i, P.IsBase (A i)) ∧
      (∀ X : Finset ↥V, X.card + k ≤ n → P.Indep X) ∧
      U.card ≤ H.card ∧ (∀ i, (A i \ U).card ≤ (B i \ H).card) ∧
      (Full P A → Full M B) := by
  let V := univ.biUnion B
  let f : ↥V → E := Subtype.val
  have inj : Function.Injective f := Subtype.val_injective
  have sub (i) : B i ⊆ V := fun _ hx => mem_biUnion.mpr ⟨i,mem_univ _,hx⟩
  have ground : (V : Set E) ⊆ M.E := by
    intro x hx
    obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
    exact (rows i).subset_ground h
  let i₀ : Fin n := ⟨0,nn⟩
  have span := (rows i₀).spanning_of_superset (show (↑(B i₀) : Set E) ⊆ V from sub i₀) ground
  let P := (M ↾ (↑V : Set E)).comapOn Set.univ f
  have bij : Set.BijOn f Set.univ (M ↾ (↑V : Set E)).E :=
    ⟨fun x _ => x.property,inj.injOn,fun x hx => ⟨⟨x,hx⟩,Set.mem_univ _,rfl⟩⟩
  have bs (X : Finset ↥V) : P.IsBase X ↔ M.IsBase (↑(X.image f) : Set E) := by
    unfold P
    rw [comapOn_isBase_iff_of_bijOn bij,span.isBase_restrict_iff,coe_image]
    have inside : f '' (X : Set ↥V) ⊆ (↑V : Set E) := by
      rintro _ ⟨x,_,rfl⟩
      exact x.property
    simp [inside]
  let A (i) := univ.filter (fun x : ↥V => f x ∈ B i)
  let U := univ.filter (fun x : ↥V => f x ∈ H)
  have eq (i) : (A i).image f = B i := by
    ext x
    constructor
    · intro hx
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact (mem_filter.mp ha).2
    intro h
    exact mem_image.mpr ⟨⟨x,sub i h⟩,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩
  have bases (i) : P.IsBase (A i) := (bs _).mpr (by rw [eq]; exact rows i)
  refine ⟨P,A,U,?_,bases,?_,?_,?_,?_⟩
  · rw [← (bases i₀).encard_eq_eRank,Set.encard_coe_eq_coe_finsetCard,
      ← card_image_of_injective _ inj,eq,baseSize rk (rows i₀)]
  · intro X small
    refine comapOn_indep_iff.mpr ⟨restrict_indep_iff.mpr ⟨?_,?_⟩,inj.injOn,Set.subset_univ _⟩
    · rw [← coe_image]
      apply smallIndep hg
      · intro x hx
        obtain ⟨a,_,rfl⟩ := mem_image.mp hx
        exact ground a.property
      rw [card_image_of_injective _ inj]
      omega
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  · exact card_le_card_of_injOn f (fun a h => (mem_filter.mp h).2) inj.injOn
  · intro i
    apply card_le_card_of_injOn f _ inj.injOn
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨(mem_filter.mp a).2,fun h => b (mem_filter.mpr ⟨mem_univ _,h⟩)⟩
  rintro ⟨G,g,col⟩
  refine ⟨fun j i => f (G j i),⟨fun j => inj.comp (g.injective j),?_⟩,?_⟩
  · intro i
    rw [← eq i,← g.rows i,image_image]
    rfl
  intro j
  have b := (bs _).mp (col j)
  rw [cols,image_image] at b
  exact b

end RotaHighGirth.Growing
