module
public import RotaHighGirth.LossReservoir

/-! Permute only the free occurrences in a selected group of columns. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}
variable {b L : ℕ} {U : Finset E}
  {A C F Y R : Fin n → Finset E} {row : E → Fin n}
  {x y : E} {S : Finset (Fin n)}

variable {O D : Fin n → Fin n → E} {a : ℝ} {i : Fin n}

variable {Q R' : Finset (Fin n)}

def restricted (B P : Fin n → Finset E) (O : Fin n → Fin n → E)
    (Q : Finset (Fin n)) (i : Fin n) :=
  (Q ∩ columns B P i).image fun j => O j i

theorem Filled.subpool (f : Filled B P O) (Q : Finset (Fin n)) (i : Fin n) :
    restricted B P O Q i ⊆ available B P i := by
  rw [← (f i).2]
  exact image_subset_image inter_subset_right

theorem Filled.memPool (f : Filled B P O) (Q : Finset (Fin n))
    (vac : i ∈ vacant B P j) :
    O j i ∈ restricted B P O Q i ↔ j ∈ Q := by
  have jc : j ∈ columns B P i := mem_filter.mpr ⟨mem_univ _,vac⟩
  constructor
  · intro hit
    obtain ⟨l,hl,eq⟩ := mem_image.mp hit
    exact (f i).1 (mem_inter.mp hl).2 jc eq ▸ (mem_inter.mp hl).1
  exact fun jg => mem_image.mpr ⟨j,mem_inter.mpr ⟨jg,jc⟩,rfl⟩

theorem Filled.shuffleAway (f : Filled B P O) (σ : Actions (restricted B P O Q)) (out : j ∉ Q) :
    whole B P (shuffled O σ) j = whole B P O j := by
  unfold whole freeCells
  congr 1
  apply image_congr
  intro i vi
  exact dite_eq_right ((f.memPool Q vi).not.mpr out)

theorem Filled.reshuffle (f : Filled B P O) (σ : Actions (restricted B P O Q)) :
    Filled B P (shuffled O σ) := by
  intro i
  let g (x : E) := if e : x ∈ restricted B P O Q i then (σ i ⟨x,e⟩).val else x
  have mem (x : E) (hx : x ∈ restricted B P O Q i) : g x ∈ restricted B P O Q i := by
    simp only [g,dite_eq_left hx]
    exact Subtype.property _
  have inj : Function.Injective g := by
    intro x y eq
    by_cases a : x ∈ restricted B P O Q i
    · have b : y ∈ restricted B P O Q i := by
        by_contra no
        have v := mem x a
        rw [eq,show g y = y by simp [g,no]] at v
        exact no v
      simp only [g,dite_eq_left a,dite_eq_left b] at eq
      exact congrArg Subtype.val ((σ i).injective (Subtype.ext eq))
    have b : y ∉ restricted B P O Q i := by
      intro yes
      have v := mem y yes
      rw [← eq,show g x = x by simp [g,a]] at v
      exact a v
    simpa [g,a,b] using eq
  have inc : (columns B P i).image (fun j => shuffled O σ j i) ⊆ available B P i := by
    intro z hz
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hz
    change g (O j i) ∈ _
    by_cases c : O j i ∈ restricted B P O Q i
    · exact f.subpool Q _ (mem _ c)
    rw [show g (O j i) = O j i by simp [g,c]]
    exact f.inRow (mem_filter.mp hj).2
  have unique : Set.InjOn (fun j => shuffled O σ j i) ↑(columns B P i) :=
    fun _ hj _ hl eq => (f i).1 hj hl (inj eq)
  refine ⟨unique,eq_of_subset_of_card_le inc ?_⟩
  rw [card_image_of_injOn unique,← (f i).2,card_image_of_injOn (f i).1]

theorem Filled.poolParams (f : Filled B P O) (h : Frozen M B P k a)
    (r : Bounds n k a b) (q : Scale n k b L) (rk : M.eRank = n)
    (sz : Q.card = 5*b) (enough : ∀ i, 3*b ≤ (Q ∩ columns B P i).card) :
    Params M (restricted B P O Q) (5*b) k b a := by
  have := q.cost
  have := q.pos
  have := q.small
  refine ⟨rk,r.large,by omega,by omega,r.log.trans r.big,r.small,r.cost,?_,?_⟩
  · intro i
    rw [restricted,card_image_of_injOn ((f i).1.mono (coe_subset.mpr inter_subset_right))]
    exact ⟨by have := enough i; omega,(card_le_card inter_subset_left).trans_eq sz⟩
  intro i j ne
  exact ((h.params rk r).sep i j ne).mono (f.subpool _ _) (f.subpool _ _)

end RotaHighGirth.Growing.Loss
