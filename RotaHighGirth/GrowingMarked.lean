module

public import RotaHighGirth.GrowingSample

@[expose] public section
namespace RotaHighGirth.Growing.Permission
open Finset RotaAllocation RotaRectangular
open scoped Classical
noncomputable section
variable {E I J : Type*} [DecidableEq E] [Fintype E] {n m : ℕ}
variable {Q : Fin n → Finset E} {A : Finset E}

omit [Fintype E] in
/-- Give the marked entries of each row distinct possible outcomes of
a uniform draw. Unused outcomes leave the cell unrestricted on common labels. -/
theorem tagRows (r : E → Fin n) (hm : 0 < m)
    (small : ∀ i, 400*(A.filter fun e => r e = i).card ≤ m) :
    ∃ b : E → Fin m, Set.InjOn (fun e => (r e,b e)) A ∧
      ∀ i, 400*(tags r b A i).card ≤ m := by
  let D (i : Fin n) := A.filter fun e => r e = i
  have pick (i : Fin n) : ∃ f : E → Fin m, Set.InjOn f (D i) := by
    obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
      (show Fintype.card ↥(D i) ≤ Fintype.card (Fin m) by
        rw [Fintype.card_coe,Fintype.card_fin]
        unfold D
        have := small i
        omega)
    refine ⟨fun e => if he : e ∈ D i then g ⟨e,he⟩ else ⟨0,hm⟩,?_⟩
    intro x hx y hy eq
    change x ∈ D i at hx
    change y ∈ D i at hy
    simp only [dite_eq_left hx,dite_eq_left hy] at eq
    exact congrArg Subtype.val (g.injective eq)
  choose f hf using pick
  refine ⟨fun e => f (r e) e,?_,fun i =>
    (Nat.mul_le_mul_left 400 card_image_le).trans (small i)⟩
  intro x hx y hy eq
  have rr : r x = r y := congrArg Prod.fst eq
  have ff : f (r x) x = f (r y) y := congrArg Prod.snd eq
  rw [rr] at ff
  exact hf (r y) (mem_filter.mpr ⟨hx,rr⟩) (mem_filter.mpr ⟨hy,rfl⟩) ff

/-- Simultaneous rank and occupancy control with no girth hypothesis.
Every selected part is a basis and carries at most one mark from any row. -/
theorem markedPartition {α : Type*} {M : Matroid α}
    (large : 1000000 ≤ n) (hm : 0 < m) (scale : 12*Real.log n/n ≤ 1/(m:ℝ))
    (r : E → Fin n) (π : E → α) (rank : M.eRank = n)
    (size : Fintype.card E = n*n) (book : Catalogue n (occRank M π))
    (small : ∀ i, 400*(A.filter fun e => r e = i).card ≤ m) :
    ∃ T : Fin n → Finset E, Partition univ T ∧
      ∀ j, Set.InjOn π ↑(T j) ∧ M.IsBase (π '' (T j : Set E)) ∧
        Set.InjOn r ↑(T j ∩ A) ∧ (T j ∩ A).card ≤ n/100 := by
  obtain ⟨b,inj,thin⟩ := tagRows r hm small
  obtain ⟨P,test,cap⟩ := chooseColumnMasks large hm book r b inj scale thin
  obtain ⟨T,part,sub,full⟩ := selectBases univ P M π n rank
    (by rw [card_univ,Fintype.card_fin,size]) (fun _ => subset_univ _) (fun U _ => test U)
  refine ⟨T,part,?_⟩
  intro j
  have mono : T j ∩ A ⊆ P j ∩ A := inter_subset_inter (sub j) Subset.rfl
  exact ⟨(full j).2.1,(full j).2.2, (cap j).1.mono (coe_subset.mpr mono),
    (card_le_card mono).trans (cap j).2⟩

end
end RotaHighGirth.Growing.Permission
