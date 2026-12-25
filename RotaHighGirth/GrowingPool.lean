module
public import RotaHighGirth.GrowingAssembly
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

/-- Each unused row entry carries its row index until the column allocation. -/
abbrev Occ (n : ℕ) (E : Type*) := Σ _ : Fin n, E

def pool (R : Fin n → Finset E) : Finset (Occ n E) :=
  univ.sigma R

def label (a : Occ n E) := a.2

omit [DecidableEq E] in
theorem poolCard (R : Fin n → Finset E) : (pool R).card = ∑ i, (R i).card :=
  card_sigma _ _

theorem poolLabels (inside : ∀ i, R i ⊆ H) : (pool R).image label ⊆ H := by
  intro x hx
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  exact inside a.1 (mem_sigma.mp ha).2

theorem sumFrequency (R : Fin n → Finset E) (X : Finset E) :
    ∑ i, (X ∩ R i).card = ∑ e ∈ X, freq R e := by
  simpa only [filter_mem_eq_inter,freq] using countEdges univ X (fun i e => e ∈ R i)

theorem poolSupply (R : Fin n → Finset E) (X : Finset E) :
    supply (pool R) label X = ∑ e ∈ X, freq R e := by
  rw [← sumFrequency,supply,pool,filter_sigma,card_sigma]
  apply sum_congr rfl
  intro i _
  congr 1
  ext x
  rw [mem_filter,mem_inter]
  exact and_comm

/-- Allocation forgets the identity of each occurrence. The number of
columns requesting a label still equals the number of rows offering it. -/
theorem allocatedFrequency {Q : Fin n → Finset (Occ n E)} (part : Partition (pool R) Q)
    (inj : ∀ j, Set.InjOn (label (n := n) (E := E)) ↑(Q j)) (e : E) :
    freq (fun j => (Q j).image label) e = freq R e := by
  let U (j : Fin n) := (Q j).filter fun a => label a ∈ ({e} : Finset E)
  have rest : Partition ((pool R).filter fun a => label a ∈ ({e} : Finset E)) U := by
    refine ⟨fun j => filter_subset_filter _ (part.1 j),?_⟩
    intro a ha
    obtain ⟨h,he⟩ := mem_filter.mp ha
    obtain ⟨j,hj,unique⟩ := part.2 a h
    exact ⟨j,mem_filter.mpr ⟨hj,he⟩,fun l hl => unique l (mem_filter.mp hl).1⟩
  have eq (j : Fin n) : (U j).card = ({e} ∩ (Q j).image label).card := by
    have one : Set.InjOn (label (n := n) (E := E)) ↑(U j) := (inj j).mono (coe_subset.mpr (filter_subset _ _))
    rw [← card_image_iff.mpr one]
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      exact mem_inter.mpr ⟨(mem_filter.mp ha).2,mem_image_of_mem _ (mem_filter.mp ha).1⟩
    · intro hy
      obtain ⟨h,ha⟩ := mem_inter.mp hy
      obtain ⟨a,hm,rfl⟩ := mem_image.mp ha
      exact mem_image.mpr ⟨a,mem_filter.mpr ⟨hm,h⟩,rfl⟩
  have result := rest.sum_card
  change ∑ j, (U j).card = supply (pool R) label {e} at result
  simp_rw [eq] at result
  rw [sumFrequency (fun j => (Q j).image label),poolSupply,sum_singleton,sum_singleton] at result
  exact result

end RotaHighGirth.Growing
