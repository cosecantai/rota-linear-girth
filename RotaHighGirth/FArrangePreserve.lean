module
public import RotaHighGirth.FArrangeSelected

/-! Outside the reserve keep the entries in their original columns until
the first round in which they are selected. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Arrange
open Finset RotaAllocation RotaRectangular
open scoped Classical
variable {E : Type*} [DecidableEq E] {t n K q : ℕ}
    {D S : Fin t → Finset E} {f : Fin t → E → Fin n} {C : Finset (Fin n)}
    {ρ : Finset E → ℕ} {J : Finset E}


def retained (X : Fin t → Fin n → E) (S : Fin t → Finset E) (j : Fin n) :=
  (univ.filter fun i => X i j ∉ S i).image fun i => X i j

theorem retainedAnti (X : Fin t → Fin n → E) {A : Fin t → Finset E}
    (sub : ∀ i, S i ⊆ A i) (j : Fin n) : retained X A j ⊆ retained X S j := by
  apply image_mono
  intro i hi
  exact mem_filter.mpr ⟨mem_univ _,fun m => (mem_filter.mp hi).2 (sub i m)⟩

theorem preserve (pos : 0 < n) (sizeC : C.card = 16*K)
    (tk : t ≤ K) (size : ∀ i, (D i).card = n)
    (X : Fin t → Fin n → E)
    (row : ∀ i, Function.Injective (X i) ∧ univ.image (X i) = D i)
    (column : ∀ j, Function.Injective fun i => X i j)
    (sub : ∀ i, S i ⊆ D i) (few : ∀ i, (S i).card < 2*K)
    (part : Partial S f) (inC : ∀ i, ∀ x ∈ S i, f i x ∈ C) :
    ∃ Y : Fin t → Fin n → E,
      (∀ i, Function.Injective (Y i) ∧ univ.image (Y i) = D i) ∧
      (∀ j, Function.Injective fun i => Y i j) ∧
      (∀ j ∈ Cᶜ, retained X S j ⊆ univ.image fun i => Y i j) ∧
      ∀ i, ∀ x ∈ S i, Y i (f i x) = x := by
  have : NeZero n := ⟨pos.ne'⟩
  let A i := S i ∪ Cᶜ.image (X i)
  let g i x := if x ∈ S i then f i x else Function.invFun (X i) x
  have here i x (hx : x ∈ S i) : g i x = f i x := by simp [g,hx]
  have off i j (hx : X i j ∉ S i) : g i (X i j) = j := by
    simp only [g,ite_eq_right hx]
    exact Function.leftInverse_invFun (row i).1 j
  have split i x (hx : x ∈ A i) :
      (x ∈ S i ∧ g i x ∈ C) ∨ (g i x ∉ C ∧ X i (g i x) = x) := by
    by_cases hs : x ∈ S i
    · exact .inl ⟨hs,by rw [here _ _ hs]; exact inC _ _ hs⟩
    obtain ⟨j,hj,rfl⟩ := mem_image.mp ((mem_union.mp hx).resolve_left hs)
    exact .inr (by rw [off _ _ hs]; exact ⟨mem_compl.mp hj,rfl⟩)
  have ok : Partial A g := by
    constructor
    · intro i x hx y hy eq
      rcases split i x hx with ⟨a,b⟩|⟨a,b⟩ <;> rcases split i y hy with ⟨c,d⟩|⟨c,d⟩
      · exact part.row i a c (by rw [← here _ _ a,← here _ _ c,eq])
      · exact (c (eq ▸ b)).elim
      · exact (a (eq.symm ▸ d)).elim
      · exact b.symm.trans ((congrArg (X i) eq).trans d)
    intro i l x hx hy eq
    rcases split i x hx with ⟨a,b⟩|⟨a,b⟩ <;> rcases split l x hy with ⟨c,d⟩|⟨c,d⟩
    · exact part.col i l x a c (by rw [← here _ _ a,← here _ _ c,eq])
    · exact (c (eq ▸ b)).elim
    · exact (a (eq.symm ▸ d)).elim
    · exact column (g i x) (b.trans (by rw [eq]; exact d.symm))
  have incl i : A i ⊆ D i := by
    apply union_subset (sub i)
    rw [← (row i).2]
    exact image_mono _ (subset_univ _)
  have room i : (A i).card + 2*t ≤ n := by
    have a := card_union_le (S i) (Cᶜ.image (X i))
    have b : (Cᶜ.image (X i)).card ≤ Cᶜ.card := card_image_le
    have h := card_compl_add_card C
    rw [Fintype.card_fin] at h
    have := few i
    unfold A
    omega
  obtain ⟨Y,r,c,same⟩ := complete pos ok incl size room
  refine ⟨Y,r,c,?_,fun i x hx => by
    rw [← here _ _ hx]; exact same i x (mem_union_left _ hx)⟩
  intro j hj
  refine image_subset_iff.mpr fun i hi => mem_image.mpr ⟨i,mem_univ _,?_⟩
  have he := same i (X i j) (mem_union_right _ (mem_image_of_mem (X i) hj))
  rwa [off _ _ (mem_filter.mp hi).2] at he


end RotaHighGirth.Growing.Arrange
