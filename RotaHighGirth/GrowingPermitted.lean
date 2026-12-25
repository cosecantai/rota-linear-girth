module

public import RotaHighGirth.GrowingPatterns
public import RotaHighGirth.GrowingMarked
public import RotaHighGirth.GrowingPool

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open Permission
variable {m : ℕ}

/-- Sample permissions on the actual occurrence set of the rows. A label
outside H keeps its source row as an extra constraint in each part. -/
theorem permissionPartition (large : 1000000 ≤ n) (hm : 0 < m)
    (scale : 12*Real.log n/n ≤ 1/(m:ℝ))
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (small : ∀ i, 400*(B i \ H).card ≤ m) :
    ∃ Q : Fin n → Finset (Occ n E), Partition (pool B) Q ∧
      ∀ j, Set.InjOn (label (n := n) (E := E)) ↑(Q j) ∧ M.IsBase (↑((Q j).image label) : Set E) ∧
        Set.InjOn (fun a : Occ n E => a.1) ↑((Q j).filter fun a => label a ∉ H) ∧
        ((Q j).filter fun a => label a ∉ H).card ≤ n/100 := by
  let r (a : ↥(pool B)) := a.val.1
  let π (a : ↥(pool B)) := label a.val
  let D (i : Fin n) := univ.filter fun a => r a = i
  let A := univ.filter fun a => π a ∉ H
  have sizes (i : Fin n) := baseSize rk (rows i)
  have total : Fintype.card ↥(pool B) = n*n := by
    rw [Fintype.card_coe,poolCard,sum_const_nat (fun i _ => sizes i),card_univ,Fintype.card_fin]
  have part : Partition univ D := by
    refine ⟨fun _ => subset_univ _,fun a _ =>
      ⟨r a,mem_filter.mpr ⟨mem_univ _,rfl⟩,fun i hi => (mem_filter.mp hi).2.symm⟩⟩
  have one (i : Fin n) : Set.InjOn π ↑(D i) := by
    rintro ⟨⟨x,e⟩,h⟩ hx ⟨⟨y,f⟩,g⟩ hy eq
    have xx : x = i := (mem_filter.mp hx).2
    have yy : y = i := (mem_filter.mp hy).2
    change e = f at eq
    subst x y f
    rfl
  have row (i : Fin n) : (D i).image π = B i := by
    ext e
    constructor
    · intro he
      obtain ⟨a,h,rfl⟩ := mem_image.mp he
      rw [← (mem_filter.mp h).2]
      exact (mem_sigma.mp a.property).2
    intro he
    let a : ↥(pool B) := ⟨⟨i,e⟩,mem_sigma.mpr ⟨mem_univ _,he⟩⟩
    exact mem_image.mpr ⟨a,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  have base (i : Fin n) : occRank M π (D i) = n := by
    apply Nat.cast_injective (R := ℕ∞)
    rw [occRank_cast,← coe_image,row,(rows i).spanning.eRk_eq,rk]
  have rank : occRank M π univ = n := by
    apply le_antisymm
    · apply ENat.natCast_le_natCast.mp
      rw [occRank_cast,← rk]
      exact M.eRk_le_eRank _
    exact (base ⟨0,by omega⟩).symm.trans_le ((occRank_law M π).mono (subset_univ _))
  have ind (i : Fin n) : occRank M π (D i) = (D i).card := by
    rw [base,← card_image_iff.mpr (one i),row,sizes]
  have cat : Catalogue n (occRank M π) :=
    patternBound (by omega) (occRank_law M π) part ind base rank
  have thin (i : Fin n) : 400*(A.filter fun a => r a = i).card ≤ m := by
    apply le_trans _ (small i)
    apply Nat.mul_le_mul_left
    apply card_le_card_of_injOn π
    · intro a h
      obtain ⟨ha,eq⟩ := mem_filter.mp h
      rw [← row]
      exact mem_sdiff.mpr ⟨mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _,eq⟩),
        (mem_filter.mp ha).2⟩
    exact (one i).mono (fun a h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
  obtain ⟨T,parts,ok⟩ := markedPartition large hm scale r π rk total cat thin
  let Q (j : Fin n) := (T j).image Subtype.val
  refine ⟨Q,⟨fun j a ha => ?_,?_⟩,?_⟩
  · obtain ⟨x,_,rfl⟩ := mem_image.mp ha
    exact x.property
  · intro a ha
    obtain ⟨j,hj,uniq⟩ := parts.2 ⟨a,ha⟩ (mem_univ _)
    refine ⟨j,mem_image_of_mem _ hj,?_⟩
    intro l hl
    obtain ⟨x,hx,eq⟩ := mem_image.mp hl
    have eq' : x = (⟨a,ha⟩ : ↥(pool B)) := Subtype.ext eq
    exact uniq l (eq' ▸ hx)
  intro j
  obtain ⟨inj,b,rights,num⟩ := ok j
  have filt : ((Q j).filter fun a => label a ∉ H) = (T j ∩ A).image Subtype.val := by
    ext a
    constructor
    · intro ha
      obtain ⟨inQ,out⟩ := mem_filter.mp ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp inQ
      exact mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,mem_filter.mpr ⟨mem_univ _,out⟩⟩,rfl⟩
    intro ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hx).1,
      (mem_filter.mp (mem_inter.mp hx).2).2⟩
  rw [filt]
  refine ⟨?_,?_,?_,card_image_le.trans num⟩
  · intro x hx y hy same
    obtain ⟨x,ax,rfl⟩ := mem_image.mp hx
    obtain ⟨y,ay,rfl⟩ := mem_image.mp hy
    exact congrArg Subtype.val (inj ax ay same)
  · unfold Q
    rw [image_image,coe_image]
    exact b
  intro x hx y hy same
  obtain ⟨x,ax,rfl⟩ := mem_image.mp hx
  obtain ⟨y,ay,rfl⟩ := mem_image.mp hy
  exact congrArg Subtype.val (rights ax ay same)

end RotaHighGirth.Growing
