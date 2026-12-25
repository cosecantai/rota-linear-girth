module

public import RotaHighGirth.Main
public import Mathlib.Combinatorics.Matroid.Rank.ENat
public import Mathlib.Combinatorics.Matroid.Circuit

@[expose] public section
namespace RotaHighGirth
open Finset
variable {R E : Type*} [Fintype R] [DecidableEq E]

/-- Number of rows in which a label occurs. -/
def freq (B : R → Finset E) (e : E) : ℕ :=
  (univ.filter fun i => e ∈ B i).card

/-- Count a bipartite incidence relation in both directions. -/
theorem countEdges {X Y : Type*} (s : Finset X) (t : Finset Y)
    (P : X → Y → Prop) [∀ i, DecidablePred (P i)] :
    ∑ i ∈ s, (t.filter (P i)).card =
    ∑ j ∈ t, (s.filter fun i => P i j).card := by
  simp only [card_filter]
  rw [sum_comm]

private theorem countBound {X Y : Type*} (s : Finset X) (t : Finset Y)
    (P : X → Y → Prop) [∀ i, DecidablePred (P i)] {q : ℕ} (hq : 0 < q)
    (h : ∀ i ∈ s, q ≤ (t.filter (P i)).card)
    (h' : ∀ j ∈ t, (s.filter fun i => P i j).card ≤ q) : s.card ≤ t.card := by
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ = ∑ _i ∈ s, q := by simp
    _ ≤ ∑ i ∈ s, (t.filter (P i)).card := sum_le_sum h
    _ = _ := countEdges s t P
    _ ≤ ∑ _j ∈ t, q := sum_le_sum h'
    _ = _ := by simp

/-- A Hall matching can simultaneously cover all degree-q labels and avoid
a forbidden set of labels of degree below q. The only extra premise needed
is Hall's condition on the allowed edges. This also covers the reserved rounds
of Section 5. -/
theorem saturatingMatching (B : R → Finset E) (F : Finset E) {q : ℕ} (hq : 0 < q)
    (row : ∀ i, (B i).card = q) (col : ∀ e, freq B e ≤ q)
    (allow : ∀ e ∈ F, freq B e < q)
    (hall : ∀ s : Finset R, s.card ≤ (s.biUnion fun i => B i \ F).card) :
    ∃ f : R → E, Function.Injective f ∧ (∀ i, f i ∈ B i \ F) ∧
      ∀ e, freq B e = q → ∃ i, f i = e := by
  classical
  let U := univ.biUnion B
  let A (i : R) := B i \ F
  have hA (i : R) : A i ⊆ U := fun _ he =>
    mem_biUnion.mpr ⟨i, mem_univ _, (mem_sdiff.mp he).1⟩
  have large : Fintype.card R ≤ U.card := by
    rw [← card_univ]
    exact (hall _).trans (card_le_card (fun e he => by
      obtain ⟨i, -, hi⟩ := mem_biUnion.mp he
      exact hA _ hi))
  let D := Fin (U.card - Fintype.card R)
  let G : R ⊕ D → Finset E := Sum.elim A (fun _ => U.filter fun e => freq B e < q)
  have sub (i : R ⊕ D) : G i ⊆ U := by
    cases i
    · exact hA _
    · exact filter_subset _ _
  have size : Fintype.card (R ⊕ D) = U.card := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hall' (s : Finset (R ⊕ D)) : s.card ≤ (s.biUnion G).card := by
    let I : Finset R := univ.filter fun i => Sum.inl i ∈ s
    by_cases dummy : ∃ j : D, Sum.inr j ∈ s
    · obtain ⟨j,hj⟩ := dummy
      let T := U \ s.biUnion G
      have sat (e : E) (he : e ∈ T) : freq B e = q := by
        refine (col e).antisymm (le_of_not_gt fun h => (mem_sdiff.mp he).2 ?_)
        exact mem_biUnion.mpr ⟨Sum.inr j,hj,mem_filter.mpr ⟨(mem_sdiff.mp he).1,h⟩⟩
      have out : T.card ≤ Iᶜ.card := by
        apply countBound T Iᶜ (fun e i => e ∈ B i) hq
        · intro e he
          have eq : (Iᶜ.filter fun i => e ∈ B i) = (univ.filter fun i => e ∈ B i) := by
            ext i
            simp only [mem_filter, mem_compl, I, mem_univ, true_and, and_iff_right_iff_imp]
            intro hie hi
            have hne : e ∉ F := fun h => (allow e h).ne (sat e he)
            exact (mem_sdiff.mp he).2 (mem_biUnion.mpr
              ⟨Sum.inl i, hi, mem_sdiff.mpr ⟨hie,hne⟩⟩)
          rw [eq]
          exact (sat e he).ge
        · intro i _
          rw [← row i]
          exact card_le_card fun _ h => (mem_filter.mp h).2
      have dec : Iᶜ.card ≤ sᶜ.card := by
        rw [← card_image_of_injective Iᶜ (Sum.inl_injective (β := D))]
        apply card_le_card
        intro a ha
        obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
        simpa [I] using hi
      have rem := card_sdiff_add_card_eq_card (show s.biUnion G ⊆ U by
        intro e he
        obtain ⟨i,-,hi⟩ := mem_biUnion.mp he
        exact sub _ hi)
      rw [card_compl s, size] at dec
      have := card_le_univ s
      dsimp [T] at out
      omega
    · have cut : s ⊆ I.image Sum.inl := by
        intro a ha
        cases a with
        | inl i => exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,ha⟩,rfl⟩
        | inr j => exact (dummy ⟨j,ha⟩).elim
      apply ((card_le_card cut).trans card_image_le).trans
      apply (hall I).trans
      apply card_le_card
      intro e he
      obtain ⟨i,hi,hie⟩ := mem_biUnion.mp he
      exact mem_biUnion.mpr ⟨Sum.inl i,(mem_filter.mp hi).2,hie⟩
  obtain ⟨g,hg,inside⟩ := (all_card_le_biUnion_card_iff_existsInjective' G).mp hall'
  have full : univ.image g = U := by
    apply eq_of_subset_of_card_le
    · intro e he
      obtain ⟨i,-,rfl⟩ := mem_image.mp he
      exact sub _ (inside i)
    · rw [card_image_of_injective _ hg, card_univ, size]
  refine ⟨fun i => g (.inl i),hg.comp Sum.inl_injective,fun i => inside (.inl i),?_⟩
  intro e he
  obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (univ.filter fun i => e ∈ B i).card from lt_of_lt_of_eq hq he.symm)
  have hU : e ∈ U := mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩
  rw [← full] at hU
  obtain ⟨a,-,rfl⟩ := mem_image.mp hU
  cases a with
  | inl j => exact ⟨j,rfl⟩
  | inr j => exact ((mem_filter.mp (inside (.inr j))).2.ne he).elim

/-- Construct a proper grid with q columns from arbitrary finite rows of
size q and label frequencies at most q. No finiteness of the ground type. -/
theorem properGrid (B : R → Finset E) (q : ℕ)
    (row : ∀ i, (B i).card = q) (col : ∀ e, freq B e ≤ q) :
    ∃ G : Fin q → R → E, (∀ j, Function.Injective (G j)) ∧
      (∀ i, univ.image (fun j => G j i) = B i) := by
  classical
  induction q generalizing B with
  | zero =>
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, ?_⟩
    intro i
    simp [card_eq_zero.mp (row i)]
  | succ q ih =>
    have hall (s : Finset R) : s.card ≤ (s.biUnion fun i => B i \ ∅).card := by
      simp only [sdiff_empty]
      apply countBound s _ (fun i e => e ∈ B i) (Nat.succ_pos q)
      · intro i hi
        rw [filter_mem_eq_inter, inter_eq_right.mpr, row]
        exact fun e he => mem_biUnion.mpr ⟨i,hi,he⟩
      · intro e _
        exact (card_le_card (filter_subset_filter _ (subset_univ s))).trans (col e)
    obtain ⟨f,hf,ha,force⟩ := saturatingMatching B ∅ (Nat.succ_pos q) row col (by simp) hall
    simp only [sdiff_empty] at ha
    let B' (i : R) := (B i).erase (f i)
    have drop (e : E) : freq B' e ≤ q := by
      have sub : (univ.filter fun i => e ∈ B' i) ⊆ (univ.filter fun i => e ∈ B i) :=
        fun i hi => mem_filter.mpr ⟨mem_univ _, (mem_erase.mp (mem_filter.mp hi).2).2⟩
      by_cases h : freq B e = q+1
      · obtain ⟨i,hi⟩ := force e h
        have strict : (univ.filter fun i => e ∈ B' i) ⊂ (univ.filter fun i => e ∈ B i) := by
          refine ⟨sub,fun bad => ?_⟩
          have := bad (show i ∈ univ.filter fun j => e ∈ B j by simp [← hi,ha])
          simp [B',hi] at this
        have := card_lt_card strict
        unfold freq at *
        omega
      · exact (card_le_card sub).trans (Nat.le_of_lt_succ (lt_of_le_of_ne (col e) h))
    obtain ⟨H,hH,hrow⟩ := ih B' (by intro i; simp [B',card_erase_of_mem (ha i),row]) drop
    refine ⟨Fin.cases f H,?_,?_⟩
    · intro j
      cases j using Fin.cases with
      | zero => exact hf
      | succ j => exact hH j
    · intro i
      have im : univ.image (fun j : Fin (q+1) => Fin.cases f H j i) =
          insert (f i) (univ.image fun j => H j i) := by
        ext e
        simp only [mem_image, mem_univ, true_and, mem_insert]
        constructor
        · rintro ⟨j,rfl⟩
          cases j using Fin.cases with
          | zero => exact Or.inl rfl
          | succ j => exact Or.inr ⟨j,rfl⟩
        · rintro (rfl|⟨j,rfl⟩)
          · exact ⟨0,rfl⟩
          · exact ⟨j.succ,rfl⟩
      rw [im, hrow]
      exact insert_erase (ha i)
end RotaHighGirth
