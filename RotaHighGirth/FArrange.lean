module
public import RotaHighGirth.FArrangeCounts

/-! Part F, section 2. Each failed round reduces the intersection while the
exceptional rows remember all entries previously selected for the reserve. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset RotaAllocation RotaRectangular Arrange
open scoped Classical
variable {E : Type*} [Fintype E] [DecidableEq E] {m n t K : ℕ} {ρ : Finset E → ℕ}
    {B : Fin m → Finset E} {D : Fin t → Finset E} {H : Finset E} {Goal : Prop}

theorem arrangeTermination (law : RankLaw ρ) (full : ρ univ = n)
    (dim : m+t=n) (tp : 0 < t) (tk : t ≤ K) (room : 16*K ≤ n)
    (rows : ∀ i, ρ (B i) = n ∧ (B i).card = n)
    (exrows : ∀ i, ρ (D i) = n ∧ (D i).card = n)
    (girth : ∀ X, X.card + K ≤ n → ρ X = X.card)
    (light : ∀ i, 60*K < (D i \ H).card)
    (rare : ∀ x ∉ H, (univ.filter fun i => x ∈ D i).card ≤ (univ.filter fun i => x ∉ B i).card)
    (search : FixedSearch (n:=n) ρ B D K Goal) : Goal := by
  have pos : 0 < n := by omega
  obtain ⟨C,_,sizeC⟩ := exists_subset_card_eq
    (show 16*K ≤ (univ : Finset (Fin n)).card by simpa using room)
  let empty : Fin t → Finset E := fun _ => ∅
  have h : Partial empty (fun _ _ => (⟨0,pos⟩ : Fin n)) :=
    ⟨by simp [Set.InjOn,empty],by simp [empty]⟩
  obtain ⟨X,row,col,_⟩ := complete pos h (D:=D) (by simp [empty])
    (fun i => (exrows i).2) (fun i => by simp [empty]; omega)
  let State (J : Finset E) (W : Fin n → Finset E) :=
    ∃ S : Fin t → Finset E, (∀ i, S i ⊆ D i) ∧
      (∀ i, over ρ J (S i) = (S i).card) ∧ W = retained X S
  refine exceptionalTermination (C:=C) (H:=H) law full dim pos (by omega) tk (by omega)
    rows girth State ⟨_,empty,by simp [empty],by simp [empty,over],rfl⟩ ?_
  rintro J _ ⟨S,sub,ind,rfl⟩ small bad
  choose A grow incl indep size using fun i =>
    chooseRow law full J (S i) (D i) (exrows i).1 (sub i) (ind i)
  have few i : (A i).card < 2*K := by rw [size]; omega
  obtain ⟨f,part,inC,pay⟩ := placeSelected law full tp tk sizeC small indep size
  obtain ⟨Y,r,c,keep,realize⟩ := preserve pos sizeC tk (fun i => (exrows i).2) X row col
    incl few part inC
  let T j := univ.image fun i => Y i j
  have rank j : ρ (T j) = t := by
    have card : (T j).card = t := by
      unfold T
      rw [card_image_of_injective _ (c j),card_univ,Fintype.card_fin]
    exact (girth _ (by rw [card]; omega)).trans card
  obtain ⟨U,F,source,often,common,fixed,fail,short⟩ := (search Y r c rank).resolve_left bad
  exact ⟨⟨retained X A,T,U,F,fun j _ => retainedAnti X grow j,keep,
    fun j _ => retainedSmall j,
    fun x hx => (retainedRare pos C row A x).trans (rare x hx),
    retainedMany tp sizeC row col light few,pay Y realize,
    source,often,common,fixed,fail,short⟩,
    A,incl,fun i => overShrink law inter_subset_left (indep i),rfl⟩

end RotaHighGirth.Growing
