module
public import RotaHighGirth.FSearchInitial

/-! Put the chosen exceptional permutations on the last t input rows.
Each regular row contributes at most k marks. Exceptional rows contribute
all their entries, and are automatically blocked at every destination. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked RotaHighGirth.Growing
open scoped Classical
variable {E : Type*} [DecidableEq E] {m n t k K : ℕ} {μ : Finset (Occ n n) → ℕ}
  {ρ : Finset E → ℕ} {B : Fin m → Finset E} {T : Fin n → Finset E} {H : Finset E}
  {π : Occ n n → E} {σ : Fin m ↪ Fin n} {Z P : Board n n} {M R : Finset (Occ n n)}


def anchors (τ : Fin t ↪ Fin n) (j : Fin n) : Finset (Occ n n) :=
  univ.image fun i => (τ i,j)

def marked (m : ℕ) (π : Occ n n → E) (H : Finset E) :=
  univ.filter fun p => m ≤ p.1.val ∨ π p ∉ H

variable {τ : Fin t ↪ Fin n}

theorem mem_anchors {x : Occ n n} {j} : x ∈ anchors τ j ↔
    (∃ i, τ i = x.1) ∧ x.2 = j := by
  rcases x with ⟨i,b⟩
  simp [anchors,eq_comm]

theorem inAnchors {x : Occ n n} : x ∈ used (anchors τ) ↔ ∃ i, τ i = x.1 := by
  simp [mem_anchors]

theorem anchors_card (τ : Fin t ↪ Fin n) (j) : (anchors τ j).card = t := by
  rw [anchors,card_image_of_injective _ (fun _ _ eq => τ.injective (congrArg Prod.fst eq))]
  simp

structure Split (σ : Fin m ↪ Fin n) (τ : Fin t ↪ Fin n) : Prop where
  dim : m+t=n
  left : ∀ i, (σ i).val < m
  right : ∀ i, m ≤ (τ i).val
  cases : ∀ i, (∃ j, σ j = i) ∨ ∃ j, τ j = i

variable (split : Split σ τ)
include split

theorem Split.regular :
    Partition (used (anchors τ))ᶜ (fun i => row n (σ i)) := by
  constructor
  · intro i x hx
    apply mem_compl.mpr
    intro g
    obtain ⟨a,eq⟩ := inAnchors.mp g
    exact (split.left i).not_ge ((eq.trans (mem_row.mp hx)) ▸ split.right a)
  intro x hx
  obtain ⟨i,hi⟩ := (split.cases x.1).resolve_right (fun h => mem_compl.mp hx (inAnchors.mpr h))
  exact ⟨i,mem_row.mpr hi.symm,fun j hj => σ.injective ((mem_row.mp hj).symm.trans hi.symm)⟩

theorem Split.bolted (π : Occ n n → E) (H : Finset E) :
    Bolted (anchors τ) (marked m π H) := by
  constructor
  · intro j e he
    obtain ⟨⟨i,eq⟩,_⟩ := mem_anchors.mp he
    exact mem_filter.mpr ⟨mem_univ _,Or.inl (eq ▸ split.right i)⟩
  intro j e he
  obtain ⟨i,eq⟩ := inAnchors.mp he
  exact ⟨(τ i,j),mem_anchors.mpr ⟨⟨i,rfl⟩,rfl⟩,eq⟩

theorem Split.safe (π : Occ n n → E) (H : Finset E) (i : Fin m)
    (x : Occ n n) (hx : x ∈ row n (σ i)) (hot : π x ∈ H) : x ∉ marked m π H := by
  intro h
  have a := ((mem_filter.mp h).2.resolve_right (fun no => no hot))
  rw [mem_row.mp hx] at a
  exact (split.left i).not_ge a

theorem Split.total (few : t ≤ k) (small : ∀ i, count M (row n (σ i)) ≤ k) :
    M.card ≤ n*(2*k) := by
  let Z := anchors τ
  have part : Partition (M \ used Z) (fun i => row n (σ i) ∩ M) := by
    refine ⟨fun i x hx => mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      mem_compl.mp (split.regular.1 i (mem_inter.mp hx).1)⟩,?_⟩
    intro x hx
    obtain ⟨i,hi,h⟩ := split.regular.2 x (mem_compl.mpr (mem_sdiff.mp hx).2)
    exact ⟨i,mem_inter.mpr ⟨hi,(mem_sdiff.mp hx).1⟩,fun j g => h j (mem_inter.mp g).1⟩
  have reg : (M \ used Z).card ≤ m*k := by
    rw [← part.sum_card]
    exact (sum_le_sum (s:=univ) (fun i _ => small i)).trans_eq (by simp)
  have fixed : (used Z).card ≤ n*t := by
    apply card_biUnion_le.trans
    simp [Z,anchors_card]
  have h : M.card ≤ (M \ used Z).card + (used Z).card := card_le_card_sdiff_add_card
  have := split.dim
  linarith [Nat.mul_le_mul_right k (by omega : m ≤ n),Nat.mul_le_mul_left n few]

theorem Split.frame (law : RowRank n n μ) (labels : RankLaw ρ)
    (pull : ∀ S, μ S = ρ (S.image π))
    (rowLabels : ∀ i, (row n (σ i)).image π = B i)
    (fixed : ∀ j, (anchors τ j).image π = T j)
    (ind : ∀ j, ρ (T j) = t) (freqEx : ∀ x, freq T x ≤ t) :
    Frame μ ρ B T σ π (anchors τ) t := by
  refine ⟨split.dim,law,labels,pull,rowLabels,split.regular,?_,fixed,
    anchors_card τ,freqEx,?_⟩
  · refine ⟨⟨fun j => by rw [pull,fixed,ind,anchors_card],
      fun i l => (card_le_card inter_subset_right).trans_eq (row_card ..),?_⟩,?_⟩
    · intro x i j hi hj
      exact (mem_anchors.mp hi).2.symm.trans (mem_anchors.mp hj).2
    intro j x hx y hy eq
    exact Prod.ext eq ((mem_anchors.mp (mem_inter.mp hx).1).2.trans
      (mem_anchors.mp (mem_inter.mp hy).1).2.symm)
  intro x
  have reg : freq B x ≤ m := (card_le_univ _).trans_eq (Fintype.card_fin m)
  exact (Nat.add_le_add reg (freqEx x)).trans_eq split.dim

end RotaHighGirth.Fixed
