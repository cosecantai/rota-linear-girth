module
public import RotaHighGirth.EBoard
public import RotaHighGirth.EBisect

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid RotaAllocation RotaRectangular RotaRectangular.Capacity Arrange
open scoped Classical
variable {E : Type*} [DecidableEq E] {n h m r q a : ℕ} {B : Fin n → Finset E}
  {ρ : Finset E → ℕ} {F : Finset E}
variable {D : Finset (Fin n)} {V : Fin n → Finset E} {b : ℕ}
variable [Fintype E] {P k c : ℕ} {side : Fin n → Bool}
  {W : Fin n → Finset E} {J : Bool → Finset E}

def hot (W : Fin n → Finset E) (h : ℕ) := univ.filter (fun x => h < freq W x)

def booked (B W : Fin n → Finset E) (h : ℕ) (i : Fin n) :=
  W i ∪ (B i ∩ hot W h)

def available (B W : Fin n → Finset E) (h : ℕ) (side : Fin n → Bool)
    (J : Bool → Finset E) (z : Bool) (i : Fin n) :=
  if side i = z then (B i \ booked B W h i) ∩ J z else ∅

def lost (B W : Fin n → Finset E) (h : ℕ) (side : Fin n → Bool)
    (J : Bool → Finset E) (i : Fin n) :=
  (B i \ booked B W h i) \ J (side i)

def rating (ρ : Finset E → ℕ) (J : Bool → Finset E) := ρ (J true) + ρ (J false)

structure Selection (ρ : Finset E → ℕ) (B : Fin n → Finset E) (k h P : ℕ)
    (side : Fin n → Bool) (J : Bool → Finset E) (W : Fin n → Finset E) : Prop where
  high : ∀ z, n-k ≤ ρ (J z)
  sub : ∀ i, W i ⊆ B i
  ind : ∀ i, over ρ (J (!side i)) (W i) = (W i).card
  size : ∀ i, (W i).card = n - ρ (J (!side i))
  charge : (∑ i, (lost B W h side J i).card) + P*n*rating ρ J ≤ P*n*(n+n)

theorem bookedMono {U : Fin n → Finset E} (le : ∀ i, W i ⊆ U i) (i : Fin n) :
    booked B W h i ⊆ booked B U h i := by
  apply union_subset_union (le i)
  apply inter_subset_inter (Subset.refl _)
  intro x hx
  refine mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hx).2 ?_⟩
  apply card_le_card
  intro a ha
  exact mem_filter.mpr ⟨mem_univ _,le a (mem_filter.mp ha).2⟩

theorem shrinkSide (law : RankLaw ρ) (full : ρ univ = n)
    (rows : ∀ i, ρ (B i) = n) (s : Selection ρ B k h P side J W)
    (z : Bool) (sub : F ⊆ J z) (sm : ρ F < ρ (J z)) (hi : n-k ≤ ρ F)
    (cheap : (∑ i, (available B W h side J z i \ F).card) <
      P*n*(ρ (J z)-ρ F)) :
    ∃ J' W', Selection ρ B k h P side J' W' ∧ rating ρ J' < rating ρ J := by
  let J' (u : Bool) := if u = z then F else J u
  have down (u) : J' u ⊆ J u := by
    by_cases hu : u = z
    · simpa [J',hu] using sub
    simp [J',hu]
  choose W' hw using fun i => chooseRow law full (J' (!side i)) (W i) (B i)
    (rows i) (s.sub i) (overShrink law (down _) (s.ind i))
  have le (i) : W i ⊆ W' i := (hw i).1
  have delta : rating ρ J' + (ρ (J z)-ρ F) = rating ρ J := by
    cases z <;> simp [rating,J'] <;> omega
  have cost (i) (_ : i ∈ (univ : Finset (Fin n))) :
      (lost B W' h side J' i).card ≤ (lost B W h side J i).card +
        (available B W h side J z i \ F).card := by
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro x hx
    obtain ⟨hx,notin⟩ := mem_sdiff.mp hx
    have mem : x ∈ B i \ booked B W h i := mem_sdiff.mpr
      ⟨(mem_sdiff.mp hx).1,fun h' => (mem_sdiff.mp hx).2 (bookedMono le i h')⟩
    by_cases hj : x ∈ J (side i)
    · have eq : side i = z := by
        by_contra no
        exact notin (by simpa [J',no] using hj)
      apply mem_union_right
      refine mem_sdiff.mpr ⟨?_,by simpa [J',eq] using notin⟩
      simp only [available,eq,ite_true]
      exact mem_inter.mpr ⟨mem,eq ▸ hj⟩
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem,hj⟩)
  have change := sum_le_sum cost
  rw [sum_add_distrib] at change
  have c := congrArg (fun a => P*n*a) delta
  simp only [mul_add] at c
  refine ⟨J',W',⟨?_,fun i => (hw i).2.1,fun i => (hw i).2.2.1,
    fun i => (hw i).2.2.2,?_⟩,by omega⟩
  · intro u
    unfold J'
    split
    · exact hi
    exact s.high u
  have := s.charge
  omega

theorem stableSides (law : RankLaw ρ) (full : ρ univ = n)
    (rows : ∀ i, ρ (B i) = n) (side : Fin n → Bool) (k h P : ℕ) :
    ∃ J W, Selection ρ B k h P side J W ∧
      ∀ z, ∀ F ⊆ J z, ρ F < ρ (J z) → n-k ≤ ρ F →
        P*n*(ρ (J z)-ρ F) ≤ ∑ i, (available B W h side J z i \ F).card := by
  let S := univ.filter fun a : (Bool → Finset E) × (Fin n → Finset E) =>
    Selection ρ B k h P side a.1 a.2
  have ne : S.Nonempty := by
    refine ⟨(fun _ => univ,fun _ => ∅),mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    constructor <;> simp [over,full,lost,rating]
  obtain ⟨⟨J,W⟩,hs,opt⟩ := exists_min_image S (fun a => rating ρ a.1) ne
  have s : Selection ρ B k h P side J W := (mem_filter.mp hs).2
  refine ⟨J,W,s,?_⟩
  intro z F sub sm hi
  by_contra! cheap
  obtain ⟨J',W',s',lt⟩ := shrinkSide law full rows s z sub sm hi cheap
  exact (not_lt_of_ge (opt (J',W') (mem_filter.mpr ⟨mem_univ _,s'⟩))) lt

end RotaHighGirth.Growing.ESpread
