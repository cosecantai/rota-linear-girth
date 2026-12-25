module
public import RotaHighGirth.FArrangeGroups
public import RotaHighGirth.FArrangeHall

/-! Turn the capacity partition of the selected rows into a partial array.
Any completion of this array pays the required rank in the reserve. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Arrange
open Finset RotaAllocation RotaRectangular
open scoped Classical
variable {E : Type*} [DecidableEq E] {t n K q : ℕ}
    {D S : Fin t → Finset E} {f : Fin t → E → Fin n} {C : Finset (Fin n)}
    {ρ : Finset E → ℕ} {J : Finset E}


theorem placeSelected [Fintype E] (law : RankLaw ρ) (full : ρ univ = n)
    (tp : 0 < t) (tk : t ≤ K) (sizeC : C.card = 16*K) (small : n < ρ J + 2*K)
    (ind : ∀ i, over ρ J (S i) = (S i).card) (size : ∀ i, (S i).card = n - ρ J) :
    ∃ f : Fin t → E → Fin n, Partial S f ∧ (∀ i, ∀ x ∈ S i, f i x ∈ C) ∧
    ∀ X : Fin t → Fin n → E, (∀ i, ∀ x ∈ S i, X i (f i x) = x) →
      ∀ A, t*(n-ρ (A ∪ J)) ≤ ∑ j ∈ C, (ρ (A ∪ (univ.image fun i => X i j))-ρ A) := by
  let q := n-ρ J
  let b := 3*q/t + 1
  have pos : 0 < n := by
    have h := card_le_univ C
    rw [Fintype.card_fin] at h
    omega
  let e (i) : Fin q ≃ ↥(S i) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,size])).symm
  let π (x : Fin t × Fin q) := (e x.1 x.2).val
  have row i : over ρ J (univ.image fun k : Fin q => π (i,k)) = q := by
    have eq : (univ.image fun k : Fin q => π (i,k)) = S i := by
      refine Subset.antisymm (image_subset_iff.mpr fun k _ => (e i k).property) ?_
      intro x hx
      exact mem_image.mpr ⟨(e i).symm ⟨x,hx⟩,mem_univ _,by simp [π]⟩
    rw [eq,ind,size]
  have h := selectedRank law full tp (J:=J) rfl π row
  obtain ⟨P,part,cols⟩ := Capacity.partition h (show 0 < b from Nat.succ_pos _)
    (width q t tp).1
  have fit : t*b ≤ C.card := (width q t tp).2.trans (by unfold q; omega)
  obtain ⟨g,L,inc,dis,column,inC,unique⟩ := placement law P π part cols fit
  let f (i : Fin t) (x : E) := if m : x ∈ S i then g (i,(e i).symm ⟨x,m⟩) else ⟨0,pos⟩
  have hit i (k : Fin q) : f i (e i k).val = g (i,k) := by simp [f]
  refine ⟨f,⟨?_,?_⟩,?_,?_⟩
  · intro i x hx y hy eq
    change x ∈ S i at hx
    change y ∈ S i at hy
    simp only [f,dite_eq_left hx,dite_eq_left hy] at eq
    exact congrArg Subtype.val ((e i).symm.injective (Prod.mk.inj
      (unique _ _ eq (.inl rfl))).2)
  · intro i j x hx hy eq
    simp only [f,dite_eq_left hx,dite_eq_left hy] at eq
    exact (Prod.mk.inj (unique _ _ eq (.inr (by simp [π])))).1
  · intro i x hx
    simp only [f,dite_eq_left hx]
    exact inC _
  intro X realize A
  have span j : ρ (J ∪ (P j).image π) = n := by
    have rank : ρ (J ∪ (P j).image π) - ρ J = n-ρ J := (cols j).2.2
    have lo := law.mono (show J ⊆ J ∪ (P j).image π from subset_union_left)
    have hi := (law.mono (subset_univ (J ∪ (P j).image π))).trans_eq full
    omega
  refine income law P π span L inc dis (fun j => univ.image fun i => X i j) ?_ A
  intro j x hx
  obtain ⟨⟨i,k⟩,m,rfl⟩ := mem_image.mp hx
  refine mem_biUnion.mpr ⟨g (i,k),column j _ m,mem_image.mpr ⟨i,mem_univ _,?_⟩⟩
  rw [← hit]
  exact realize _ _ (e i k).property


end RotaHighGirth.Growing.Arrange
