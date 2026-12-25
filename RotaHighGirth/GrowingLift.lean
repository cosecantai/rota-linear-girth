module

public import RotaHighGirth.Bounded

/-! Transfer between the original occurrences and representatives
of their parallel classes. We only restrict after forming all row images. -/

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid
variable {E : Type*} [DecidableEq E] {n : ℕ} {M : Matroid E} {B : Fin n → Finset E}

omit [DecidableEq E] in
private theorem baseOfSpanningSet (rk : M.eRank = n) {A : Finset E}
    (span : M.Spanning (A : Set E)) (size : A.card ≤ n) : M.IsBase A := by
  apply span.isBase_of_indep
  apply (indep_iff_eRk_eq_encard_of_finite A.finite_toSet).mpr
  apply (M.eRk_le_encard _).antisymm
  rw [Set.encard_coe_eq_coe_finsetCard, span.eRk_eq, rk]
  exact ENat.natCast_le_natCast.mpr size

omit [DecidableEq E] in
private theorem baseOfParallel (rk : M.eRank = n) {A D : Finset E}
    (base : M.IsBase A) (ground : (D : Set E) ⊆ M.E)
    (size : D.card ≤ n) (cover : ∀ e ∈ A, ∃ f ∈ D, e ∈ M.closure {f}) :
    M.IsBase D := by
  have sub : (A : Set E) ⊆ M.closure D := by
    intro e he
    obtain ⟨f,hf,h⟩ := cover e he
    exact M.closure_subset_closure (Set.singleton_subset_iff.mpr hf) h
  have span : M.Spanning D := by
    apply (spanning_iff_ground_subset_closure ground).mpr
    rw [← base.closure_eq]
    exact M.closure_subset_closure_of_subset_closure sub
  exact baseOfSpanningSet rk span size

/-- Replacing the elements of a finite basis by mutually spanning
representatives preserves the basis and is injective on its entries. -/
theorem imageBase (rk : M.eRank = n) {A : Finset E}
    (base : M.IsBase A) (p : E → E)
    (parallel : ∀ e ∈ A, p e ∈ M.closure {e} ∧ e ∈ M.closure {p e}) :
    M.IsBase (A.image p) ∧ Set.InjOn p A := by
  have bp : M.IsBase (A.image p) := by
    apply baseOfParallel rk base _ (card_image_le.trans (baseSize rk base).le)
    · intro e he
      exact ⟨p e,mem_image_of_mem p he,(parallel e he).2⟩
    intro x hx
    obtain ⟨e,he,rfl⟩ := mem_image.mp hx
    exact M.closure_subset_ground _ (parallel e he).1
  exact ⟨bp,card_image_iff.mp ((baseSize rk bp).trans (baseSize rk base).symm)⟩


/-- Parallel representatives may be chosen on the used labels alone. Their
union supports all the image bases. A solution there lifts cell by cell to
the unique original entry from the same row, preserving the column bases. -/
theorem liftRepresentatives (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (p : E → E) (parallel : ∀ e ∈ univ.biUnion B,
      p e ∈ M.closure {e} ∧ e ∈ M.closure {p e}) :
    let C := fun i => (B i).image p
    let N := M ↾ (↑(univ.biUnion C) : Set E)
    N.eRank = n ∧ (∀ i, N.IsBase (C i)) ∧ (Full N C → Full M B) := by
  let C (i : Fin n) := (B i).image p
  let S : Set E := ↑(univ.biUnion C)
  let N := M ↾ S
  change N.eRank = n ∧ (∀ i, N.IsBase (C i)) ∧ (Full N C → Full M B)
  have pack (i : Fin n) : M.IsBase (C i) ∧ Set.InjOn p (B i) :=
    imageBase rk (rows i) p (fun e he => parallel e (mem_biUnion.mpr ⟨i,mem_univ _,he⟩))
  have ground : S ⊆ M.E := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
    exact (pack i).1.subset_ground hi
  have sub (i : Fin n) : (C i : Set E) ⊆ S :=
    fun _ he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  have span (i : Fin n) : M.Spanning S :=
    (pack i).1.spanning_of_superset (sub i) ground
  refine ⟨?_,fun i => (span i).isBase_restrict_iff.mpr ⟨(pack i).1,sub i⟩,?_⟩
  · rcases Nat.eq_zero_or_pos n with zero | pos
    · change (M ↾ S).eRank = n
      rw [M.eRank_restrict S]
      apply ((M.eRk_le_eRank S).trans rk.le).antisymm
      simp [zero]
    exact (span ⟨0,pos⟩).eRank_restrict.trans rk
  rintro ⟨G,pg,bg⟩
  have chooseCell (j i : Fin n) : ∃ e ∈ B i, p e = G j i := by
    have mem : G j i ∈ C i := by
      rw [← pg.rows i]
      exact mem_image.mpr ⟨j,mem_univ _,rfl⟩
    exact mem_image.mp mem
  choose P hp eq using chooseCell
  have proper : Proper B P := by
    constructor
    · intro j a b h
      exact pg.injective j ((eq j a).symm.trans ((congrArg p h).trans (eq j b)))
    intro i
    ext e
    constructor
    · intro he
      obtain ⟨j,_,rfl⟩ := mem_image.mp he
      exact hp j i
    intro he
    have mem : p e ∈ C i := mem_image_of_mem p he
    rw [← pg.rows i] at mem
    obtain ⟨j,hj,eq'⟩ := mem_image.mp mem
    exact mem_image.mpr ⟨j,hj,(pack i).2 (hp j i) he ((eq j i).trans eq')⟩
  refine ⟨P,proper,?_⟩
  intro j
  have base : M.IsBase (cols G j) := ((span j).isBase_restrict_iff.mp (bg j)).1
  apply baseOfParallel rk base _ (proper.size j).le
  · intro e he
    obtain ⟨i,_,rfl⟩ := mem_image.mp he
    refine ⟨P j i,mem_image.mpr ⟨i,mem_univ _,rfl⟩,?_⟩
    rw [← eq j i]
    exact (parallel _ (mem_biUnion.mpr ⟨i,mem_univ _,hp j i⟩)).1
  intro e he
  obtain ⟨i,_,rfl⟩ := mem_image.mp he
  exact (rows i).subset_ground (hp j i)

end RotaHighGirth.Growing
