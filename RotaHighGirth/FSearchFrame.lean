module
public import RotaHighGirth.FSearchIntroduce
public import RotaHighGirth.GrowingShortfall
public import RotaHighGirth.Grid

/-! The bookkeeping of a fixed round. The rank on occurrences is pulled
back from labels. The regular rows partition the complement of the fixed
exceptional block. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked RotaHighGirth.Growing
open scoped Classical
variable {E : Type*} [DecidableEq E] {m n t k K : ℕ} {μ : Finset (Occ n n) → ℕ}
  {ρ : Finset E → ℕ} {B : Fin m → Finset E} {T : Fin n → Finset E} {H : Finset E}
  {π : Occ n n → E} {σ : Fin m ↪ Fin n} {Z P : Board n n} {M R : Finset (Occ n n)}


def Obstruct (ρ : Finset E → ℕ) (B : Fin m → Finset E) (T : Fin n → Finset E)
    (t K : ℕ) : Prop :=
  ∃ (U : Fin m → Finset E) (F : Fin n → Finset E),
    (∀ i, U i ⊆ B i) ∧
    (∀ x ∈ univ.biUnion U, (univ.filter fun j => x ∉ F j).card ≤ n/4) ∧
    (∀ j, n ≤ 2*(univ.filter fun i => U i ⊆ F j).card) ∧
    (∀ j, T j ⊆ F j) ∧
    (∑ j, ρ (F j) < ∑ i, (U i).card + n*t) ∧
    ∀ j, n ≤ ρ (F j) + 2*K

structure Frame (μ : Finset (Occ n n) → ℕ) (ρ : Finset E → ℕ)
    (B : Fin m → Finset E) (T : Fin n → Finset E) (σ : Fin m ↪ Fin n)
    (π : Occ n n → E) (Z : Board n n) (t : ℕ) : Prop where
  dim : m+t=n
  law : RowRank n n μ
  labels : RankLaw ρ
  pull : ∀ S, μ S = ρ (S.image π)
  rowLabels : ∀ i, (row n (σ i)).image π = B i
  regular : Partition (used Z)ᶜ (fun i => row n (σ i))
  special : Fit (used Z) μ Z
  fixed : ∀ j, (Z j).image π = T j
  size : ∀ j, (Z j).card = t
  freqEx : ∀ x, freq T x ≤ t
  freqLimit : ∀ x, freq B x + freq T x ≤ n

variable (p : Frame μ ρ B T σ π Z t)
include p

theorem Frame.imageCard {A : Finset (Occ n n)} (ind : μ A = A.card) :
    (A.image π).card = A.card :=
  le_antisymm card_image_le (ind.symm.trans_le ((p.pull A).trans_le (p.labels.bound _)))

theorem Frame.regInd (i : Fin m) : μ (row n (σ i)) = (row n (σ i)).card :=
  (p.law.rows _).trans (row_card ..).symm

theorem Frame.colInd (j) : ρ (T j) = (T j).card := by
  rw [← p.fixed,← p.pull,p.imageCard (p.special.ind j),p.special.ind]

theorem Frame.colCard (j) : (T j).card = t := by
  rw [← p.fixed,p.imageCard (p.special.ind j),p.size]

theorem Frame.foldRows (D : Finset (Occ n n)) (sub : D ⊆ (used Z)ᶜ) :
    ∑ i, ((row n (σ i) ∩ D).image π).card = D.card := by
  have part : Partition D (fun i => row n (σ i) ∩ D) := by
    refine ⟨fun _ => inter_subset_right,?_⟩
    intro e he
    obtain ⟨i,hi,h⟩ := p.regular.2 e (sub he)
    exact ⟨i,mem_inter.mpr ⟨hi,he⟩,fun l hl => h l (mem_inter.mp hl).1⟩
  exact (sum_congr rfl fun i _ => p.imageCard
    (indepSubset p.law.toRankLaw (p.regInd i) inter_subset_left)).trans part.sum_card

theorem Frame.rare (h : Fit M μ P) (x : E) :
    freq (fun j => (P j).image π) x ≤ freq B x + t := by
  let D := univ.filter fun e => π e = x
  have tally {a : ℕ} {V : Fin a → Finset (Occ n n)}
      (X : Finset (Occ n n)) (part : Partition X V) (ind : ∀ i, μ (V i) = (V i).card) :
      freq (fun j => (V j).image π) x = (X ∩ D).card := by
    have part' : Partition (X ∩ D) (fun j => V j ∩ D) := by
      refine ⟨fun i => inter_subset_inter (part.1 i) (Subset.refl _),?_⟩
      intro e he
      obtain ⟨hx,hd⟩ := mem_inter.mp he
      obtain ⟨i,hi,h⟩ := part.2 e hx
      exact ⟨i,mem_inter.mpr ⟨hi,hd⟩,fun l hl => h l (mem_inter.mp hl).1⟩
    rw [← part'.sum_card]
    unfold freq
    rw [card_filter]
    apply sum_congr rfl
    intro j _
    by_cases hx : x ∈ (V j).image π
    · rw [ite_eq_left hx]
      obtain ⟨e,he,eq⟩ := mem_image.mp hx
      have hz : V j ∩ D = {e} := by
        ext y
        simp only [mem_inter,D,mem_filter,mem_univ,true_and,mem_singleton]
        constructor
        · rintro ⟨hy,a⟩
          exact (card_image_iff.mp (p.imageCard (ind j))) hy he (a.trans eq.symm)
        rintro rfl
        exact ⟨he,eq⟩
      simp [hz]
    rw [ite_eq_right hx]
    exact (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun e h => hx (mem_image.mpr
      ⟨e,(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).2⟩)))).symm
  have reg := tally _ p.regular p.regInd
  have ex := tally _ p.special.part p.special.ind
  simp_rw [p.rowLabels] at reg
  simp_rw [p.fixed] at ex
  have ne : (used P ∩ D) ⊆ (used Z)ᶜ ∩ D ∪ (used Z ∩ D) := by
    intro e he
    by_cases hz : e ∈ used Z
    · exact mem_union_right _ (mem_inter.mpr ⟨hz,(mem_inter.mp he).2⟩)
    exact mem_union_left _ (mem_inter.mpr ⟨mem_compl.mpr hz,(mem_inter.mp he).2⟩)
  rw [tally _ h.part h.ind,reg]
  have := (card_le_card ne).trans (card_union_le ..)
  have special : freq T x ≤ t := p.freqEx x
  exact this.trans (Nat.add_le_add_left (ex.symm.trans_le special) _)

theorem Frame.labelsCl [Fintype E] {S : Finset (Occ n n)} {x : Occ n n} :
    x ∈ cl μ S ↔ π x ∈ cl ρ (S.image π) := by
  simp only [mem_cl,p.pull,image_insert]

end RotaHighGirth.Fixed
