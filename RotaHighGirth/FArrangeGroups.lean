module
public import RotaHighGirth.FArrangeRank

/-! Give each new basis its own block of reserved columns. The load
bound in Part C allows every input row inside a block to use distinct slots. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Arrange
open Finset RotaAllocation RotaRectangular
open scoped Classical
variable {E : Type*} [DecidableEq E] {t n K q : ℕ}
    {D S : Fin t → Finset E} {f : Fin t → E → Fin n} {C : Finset (Fin n)}
    {ρ : Finset E → ℕ} {J : Finset E}

open RotaRectangular.Capacity
variable {b : ℕ}

theorem groupSlots (P : Board t q) (part : Partition univ P)
    (bound : ∀ j i, load (P j) i ≤ b) :
    ∃ (a : Fin t × Fin q → Fin t) (r : Fin t × Fin q → Fin b),
      (∀ j x, x ∈ P j ↔ a x = j) ∧
      ∀ x y, a x = a y → x.1 = y.1 → r x = r y → x = y := by
  choose a owner using fun x => (part.2 x (mem_univ _)).exists
  have unique j x : x ∈ P j ↔ a x = j :=
    ⟨fun m => (part.2 x (mem_univ _)).unique (owner x) m,
      fun eq => eq ▸ owner x⟩
  have small j i : Fintype.card ↥(P j ∩ row q i) ≤ Fintype.card (Fin b) := by
    rw [Fintype.card_coe,Fintype.card_fin]
    exact bound j i
  let g (j i) := Classical.choice (Function.Embedding.nonempty_of_card_le (small j i))
  have mem x : x ∈ P (a x) ∩ row q x.1 := mem_inter.mpr ⟨owner _,mem_row.mpr rfl⟩
  refine ⟨a,fun x => g (a x) x.1 ⟨x,mem x⟩,unique,?_⟩
  have aux (j i) (x y : Fin t × Fin q) (u : x ∈ P j ∩ row q i)
      (v : y ∈ P j ∩ row q i) (eq : g j i ⟨x,u⟩ = g j i ⟨y,v⟩) : x = y :=
    congrArg Subtype.val ((g j i).injective eq)
  intro x y hj hi he
  have w : ∀ k l (m : y ∈ P k ∩ row q l), k = a y → l = y.1 →
      g k l ⟨y,m⟩ = g (a y) y.1 ⟨y,mem y⟩ := by
    rintro _ _ m rfl rfl
    rfl
  have m : y ∈ P (a x) ∩ row q x.1 := by rw [hj,hi]; exact mem _
  exact aux _ _ x y (mem x) m (he.trans (w _ _ m hj hi).symm)

theorem placement (law : RankLaw ρ) (P : Board t q) (π : Fin t × Fin q → E)
    (part : Partition univ P) (cols : ∀ j, (P j).card = q ∧
      (∀ i, load (P j) i ≤ b) ∧ over ρ J ((P j).image π) = q)
    (fit : t*b ≤ C.card) :
    ∃ (g : Fin t × Fin q → Fin n) (L : Fin t → Finset (Fin n)),
      (∀ j, L j ⊆ C) ∧ Set.PairwiseDisjoint (↑(univ : Finset (Fin t)) : Set (Fin t)) L ∧
      (∀ j, ∀ x ∈ P j, g x ∈ L j) ∧ (∀ x, g x ∈ C) ∧
      ∀ x y, g x = g y → (x.1 = y.1 ∨ π x = π y) → x = y := by
  obtain ⟨a,r,own,one⟩ := groupSlots P part (fun j => (cols j).2.1)
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin t × Fin b) ≤ Fintype.card ↥C by simpa using fit)
  let s (j : Fin t) (l : Fin b) := (e (j,l)).val
  have inj {j k u v} (h : s j u = s k v) : j = k ∧ u = v :=
    Prod.mk.inj (e.injective (Subtype.ext h))
  let L j := univ.image (s j)
  let g x := s (a x) (r x)
  refine ⟨g,L,fun j => image_subset_iff.mpr fun l _ => (e _).property,?_,?_,
    fun x => (e _).property,?_⟩
  · intro i _ j _ ne
    refine disjoint_left.mpr fun z hi hj => ?_
    obtain ⟨u,_,hu⟩ := mem_image.mp hi
    obtain ⟨v,_,hv⟩ := mem_image.mp hj
    exact ne (inj (hu.trans hv.symm)).1
  · intro j x hx
    exact mem_image.mpr ⟨r x,mem_univ _,by unfold g; rw [(own j x).mp hx]⟩
  intro x y eq same
  obtain ⟨h,u⟩ := inj eq
  rcases same with i|e
  · exact one x y h i u
  have distinct j : Set.InjOn π (P j) := by
    apply card_image_iff.mp
    exact le_antisymm card_image_le ((cols j).1.trans_le
      ((cols j).2.2.symm.trans_le ((overLaw law J).bound _)))
  exact distinct (a y) ((own _ _).mpr h) ((own _ _).mpr rfl) e

theorem rankUnion (law : RankLaw ρ) (A : Finset E)
    (T : Fin n → Finset E) (L : Finset (Fin n)) (U : Finset E)
    (span : ρ (J ∪ U) = n) (sub : U ⊆ L.biUnion T) :
    n - ρ (A ∪ J) ≤ ∑ j ∈ L, (ρ (A ∪ T j) - ρ A) := by
  have hi := law.mono (show J ∪ U ⊆ (A ∪ J) ∪ (A ∪ L.biUnion T) from
    union_subset (subset_union_right.trans subset_union_left)
      ((sub.trans subset_union_right).trans subset_union_right))
  have lo := law.mono (show A ⊆ (A ∪ J) ∩ (A ∪ L.biUnion T) from
    subset_inter subset_union_left subset_union_left)
  have sm := law.sub (A ∪ J) (A ∪ L.biUnion T)
  have aux (S : Finset (Fin n)) : over ρ A (S.biUnion T) ≤ ∑ j ∈ S, over ρ A (T j) := by
    induction S using Finset.induction_on with
    | empty => simp [over]
    | @insert i S no ih =>
      rw [biUnion_insert,sum_insert no]
      have := (overLaw law A).sub (T i) (S.biUnion T)
      omega
  apply le_trans _ (aux L)
  unfold over
  omega

theorem income (law : RankLaw ρ)
    (P : Board t q) (π : Fin t × Fin q → E)
    (span : ∀ j, ρ (J ∪ (P j).image π) = n)
    (L : Fin t → Finset (Fin n)) (inc : ∀ j, L j ⊆ C)
    (dis : Set.PairwiseDisjoint (↑(univ : Finset (Fin t)) : Set (Fin t)) L)
    (T : Fin n → Finset E) (sub : ∀ j, (P j).image π ⊆ (L j).biUnion T) (A : Finset E) :
    t*(n-ρ (A ∪ J)) ≤ ∑ j ∈ C, (ρ (A ∪ T j) - ρ A) := by
  have eq := sum_le_sum (s:=univ) (fun j _ =>
    rankUnion law A T (L j) _ (span j) (sub j))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,← sum_biUnion dis] at eq
  exact eq.trans (sum_le_sum_of_subset (biUnion_subset.mpr (fun j _ => inc j)))

end RotaHighGirth.Growing.Arrange
