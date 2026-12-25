module

public import RotaHighGirth.GrowingOptimal
public import RotaRectangular.Theorem
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v w : Fin n}
variable {L : Fin n → Finset (Fin n)} {S : Finset (Fin n)} {x y : E}

open RotaRectangular

/-- Fill a single prescribed row containing projected entries in given slots. -/
theorem extendRow {A : Finset E} (sz : A.card = n) (slot : Fin k → Fin n)
    (inj : Function.Injective slot) (a : Fin k → E)
    (unique : Function.Injective a) (mem : ∀ e, a e ∈ A) :
    ∃ f : Fin n → E, univ.image f = A ∧ ∀ e, f (slot e) = a e := by
  let b := Fintype.equivFinOfCardEq (α := ↥A) ((Fintype.card_coe A).trans sz)
  let g (e : Fin k) := b ⟨a e,mem e⟩
  have hi : Function.Injective g := by
    intro e d eq
    exact unique (congrArg Subtype.val (b.injective eq))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair slot g inj hi
  refine ⟨fun j => (b.symm (σ j)).val,?_,fun e => ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact Subtype.property _
    · intro hx
      exact mem_image.mpr ⟨σ.symm (b ⟨x,hx⟩),mem_univ _,by simp⟩
  · simp [hσ,g]

/-- A rectangular projection on an independent set of size n−k, completed row by
row. The assigned columns span with F. Unmarked cells may still repeat labels. -/
theorem reserve (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (pos : 1 ≤ k) (width : 36*k ≤ n) {F : Set E}
    (large : ((n-k : ℕ) : ℕ∞) ≤ M.eRk F) :
    ∃ (O : Fin n → Fin n → E) (L : Fin n → Finset (Fin n)),
      (∀ i, univ.image (fun j => O j i) = B i) ∧
      (∀ j, (L j).card ≤ k) ∧ (∀ i, (univ.filter fun j => i ∈ L j).card ≤ k) ∧
      (∀ j, Set.InjOn (O j) ↑(L j)) ∧
      ∀ j, M.E ⊆ M.closure ((↑((L j).image (O j)) : Set E) ∪ F) := by
  obtain ⟨K,kf,ki,kc⟩ := le_eRk_iff.mp large
  let N := M ／ K
  have pick (i : Fin n) : ∃ A : Finset E, N.IsBase (A : Set E) ∧ A ⊆ B i := by
    obtain ⟨A,base,sub⟩ := ((rows i).spanning.contract K).exists_isBase_subset
    have s : A ⊆ (B i : Set E) := fun _ h => (sub h).1
    have fin := (B i).finite_toSet.subset s
    refine ⟨fin.toFinset,?_,?_⟩
    · rwa [fin.coe_toFinset]
    · exact fun _ h => s (fin.mem_toFinset.mp h)
  choose A ha hs using pick
  let zero : Fin n := ⟨0,by omega⟩
  have nr : N.eRank = k := by
    obtain ⟨base,dis⟩ := ki.contract_isBase_iff.mp (ha zero)
    have h := base.encard_eq_eRank
    rw [Set.encard_union_eq dis,(ha zero).encard_eq_eRank,kc,rk] at h
    have add : N.eRank + ↑(n-k : ℕ) = (k : ℕ∞) + ↑(n-k : ℕ) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
      exact h
    exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top _) add
  obtain ⟨π,he,Q,hq⟩ := rectangularBases N A pos width nr ha
  choose dest hd using (fun e => hq.1.2 e (mem_univ _))
  have occ (e : Occ n k) (j : Fin n) : dest e = j ↔ e ∈ Q j :=
    ⟨fun h => h ▸ (hd e).1,fun h => ((hd e).2 j h).symm⟩
  let slot (i : Fin n) (e : Fin k) := dest (i,e)
  have inj (i : Fin n) : Function.Injective (slot i) := by
    intro e d h
    exact congrArg Prod.snd ((hq.2 (slot i d)).2.1 ((occ _ _).mp h) (hd (i,d)).1 rfl)
  have put (i : Fin n) := extendRow (baseSize rk (rows i)) (slot i) (inj i)
    (fun e => π (i,e)) (he i).1 (fun e => hs i (show π (i,e) ∈ (A i : Set E) by
      rw [← (he i).2]; exact ⟨e,rfl⟩))
  choose f hf putf using put
  let L (j : Fin n) := (Q j).image Prod.fst
  let O (j i : Fin n) := f i j
  have proj (j : Fin n) (e : Occ n k) (h : e ∈ Q j) : O j e.1 = π e := by
    rw [← (occ e j).mpr h]
    exact putf _ _
  refine ⟨O,L,hf,fun j => card_image_le.trans (hq.2 j).1.le,?_,?_,?_⟩
  · intro i
    have sub : (univ.filter fun j => i ∈ L j) ⊆ univ.image (slot i) := by
      intro j hj
      obtain ⟨⟨v,e⟩,mem,rfl⟩ := mem_image.mp (mem_filter.mp hj).2
      exact mem_image.mpr ⟨e,mem_univ _,(occ _ _).mpr mem⟩
    exact (card_le_card sub).trans (card_image_le.trans (by simp))
  · intro j a h b l eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp l
    rw [proj j x hx,proj j y hy] at eq
    exact congrArg Prod.fst ((hq.2 j).2.2.1 hx hy eq)
  · intro j
    have base := (ki.contract_isBase_iff.mp (hq.2 j).2.2.2).1
    apply Set.Subset.trans base.closure_eq.symm.subset
    apply M.closure_subset_closure
    apply Set.union_subset_union _ kf
    rintro _ ⟨e,h,rfl⟩
    exact mem_image.mpr ⟨e.1,mem_image_of_mem _ h,proj j e h⟩

end RotaHighGirth.Growing
