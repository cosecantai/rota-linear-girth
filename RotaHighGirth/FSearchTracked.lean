module
public import RotaHighGirth.FSearchTransfer

/-! Registration of marked arrivals. Before the first large deficit, no
column needs lightening. Register the one possible new mark at a column
when it next becomes short. Each registration costs a distinct departure. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked
variable {m r k : ℕ} {μ : Finset (Occ m r) → ℕ} {P Q G : Board m r}
  {M R : Finset (Occ m r)} {b j : Fin m} {x : Occ m r}
  {L : Finset (Fin m)} {f : Occ m r → Fin m}


def Near (P : Board m r) (R : Finset (Occ m r)) :=
  ∀ i, 10*(P i ∩ R).card ≤ m

def Bounded (P G : Board m r) (R : Finset (Occ m r)) :=
  ∀ i, (G i).card ≤ (P i ∩ R).card

structure Tracked (k : ℕ) (μ : Finset (Occ m r) → ℕ) (M : Finset (Occ m r))
    (P : Board m r) (L : Finset (Fin m)) (R : Finset (Occ m r)) (f : Occ m r → Fin m)
    (G : Board m r) (j : Fin m) (Q : Board m r) : Prop extends Node k μ M P L R f j Q where
  seen : Near P R → Q j ∩ M ⊆ (P j ∩ M) ∪ G j
  pending : Near P R → ∀ i, ((Q i ∩ M) \ ((P i ∩ M) ∪ G i)).card ≤ 1

theorem near_old (a : Near P (insert x R)) : Near P R := by
  intro i
  exact (Nat.mul_le_mul_left 10 (card_le_card
    (inter_subset_inter (Subset.refl _) (subset_insert _ _)))).trans (a i)

theorem Tracked.persist (w : Tracked k μ M P L R f G j Q) (new : x ∉ R)
    {G' : Board m r} (mono : ∀ i, G i ⊆ G' i) :
    Tracked k μ M P L (insert x R) (Function.update f x b) G' j Q := by
  refine ⟨w.toNode.persist new,fun h => (w.seen (near_old h)).trans
    (union_subset_union (Subset.refl _) (mono j)),?_⟩
  intro h i
  exact (card_le_card (sdiff_subset_sdiff (Subset.refl _) (union_subset_union (Subset.refl _)
    (mono i)))).trans (w.pending (near_old h) i)

theorem Tracked.advance (s : Setup k μ M P L) (bd : Bounded P G R)
    (w : Tracked k μ M P L R f G b Q) (hx : x ∈ P j) (new : x ∉ R)
    (free : ok M (Q b) x) (inc : x ∉ cl μ (Q b))
    (sat : x ∈ M → ∀ i, ∀ e ∉ R, e ∉ M → e ∈ cl μ (P i \ R)) :
    ∃ G' V, (∀ i, G i ⊆ G' i) ∧ Bounded P G' (insert x R) ∧
      Tracked k μ M P L (insert x R) (Function.update f x b) G' j V ∧ x ∉ cl μ (V j) := by
  obtain ⟨V,v,out,straight⟩ := w.toNode.transfer s hx new free inc sat
  have previous (i) : (G i).card ≤ (P i ∩ insert x R).card :=
    (bd i).trans (card_le_card (inter_subset_inter (Subset.refl _) (subset_insert _ _)))
  by_cases near : Near P (insert x R)
  · have prev := near_old near
    let D := (Q j ∩ M) \ ((P j ∩ M) ∪ G j)
    have tiny : D.card ≤ 1 := w.pending prev j
    have cover : Q j ∩ M ⊆ ((P j ∩ M) ∪ G j) ∪ D := by
      intro y hy
      by_cases z : y ∈ ((P j ∩ M) ∪ G j)
      · exact mem_union_left _ z
      exact mem_union_right _ (mem_sdiff.mpr ⟨hy,z⟩)
    have small : count M (Q j) ≤ limit m k := by
      have := (card_le_card cover).trans (card_union_le ..)
      have := card_union_le (P j ∩ M) (G j)
      have h := s.homeBound j
      have := bd j
      have := prev j
      have := s.wide
      have := s.pos
      unfold count at h ⊢
      unfold limit
      omega
    have eq := straight small
    let G' := Function.update G j (G j ∪ D)
    have mono (i) : G i ⊆ G' i := by
      by_cases ij : i = j
      · subst i; simp [G']
      simp [G',ij]
    have bound : Bounded P G' (insert x R) := by
      intro i
      by_cases ij : i = j
      · subst i
        have a : P j ∩ insert x R = insert x (P j ∩ R) := by
          ext y
          by_cases e : y = x <;> simp [e,hx]
        rw [a,card_insert_of_notMem (by simp [new])]
        simp only [G',Function.update_self]
        exact (card_union_le ..).trans (Nat.add_le_add (bd j) tiny)
      simpa only [G',Function.update_of_ne ij] using previous i
    have ne : j ≠ b := by
      rintro rfl
      exact inc (cl_contains _ _ (w.home _ (mem_sdiff.mpr ⟨hx,new⟩)))
    refine ⟨G',V,mono,bound,⟨v,?_,?_⟩,out⟩
    · intro _
      rw [eq,put_other ne]
      simp only [G',Function.update_self,← union_assoc]
      exact (inter_subset_inter (erase_subset ..) (Subset.refl _)).trans cover
    intro _ i
    rw [eq]
    by_cases bi : i = b
    · subst i
      rw [put_self]
      apply le_trans _ (show ({x} : Finset (Occ m r)).card ≤ 1 by simp)
      apply card_le_card
      intro y hy
      obtain ⟨a,c⟩ := mem_sdiff.mp hy
      obtain ⟨h,d⟩ := mem_inter.mp a
      rcases mem_insert.mp h with e|e
      · simp [e]
      exact False.elim (c ((union_subset_union (Subset.refl _) (mono b))
        (w.seen prev (mem_inter.mpr ⟨e,d⟩))))
    rw [put_other bi]
    exact (card_le_card (sdiff_subset_sdiff (inter_subset_inter (erase_subset ..) (Subset.refl _))
      (union_subset_union (Subset.refl _) (mono i)))).trans (w.pending prev i)
  exact ⟨G,V,fun _ => Subset.refl _,previous,⟨v,fun h => (near h).elim,fun h => (near h).elim⟩,out⟩

end RotaHighGirth.Fixed
