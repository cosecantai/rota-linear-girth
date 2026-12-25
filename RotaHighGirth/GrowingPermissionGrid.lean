module

public import RotaHighGirth.GrowingPermitted
public import RotaHighGirth.GrowingFinishRows

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open RotaSmallExcess
variable {Q : Fin n → Finset (Occ n E)} {m : ℕ}

/-- Read the selected outside occurrences as a partial grid. -/
theorem outsideRows (pos : 0 < n) (sizes : ∀ i, (B i).card = n)
    (part : Partition (pool B) Q)
    (inj : ∀ j, Set.InjOn (label (n := n) (E := E)) ↑(Q j))
    (rainbow : ∀ j, Set.InjOn (fun a : Occ n E => a.1) ↑((Q j).filter fun a => label a ∉ H)) :
    ∃ L O, PartialRows B (fun i => B i ∩ H) (fun j => (Q j).image label \ H) O L := by
  obtain ⟨e,_⟩ := card_pos.mp (show 0 < (B ⟨0,pos⟩).card by rw [sizes]; exact pos)
  let T (j : Fin n) := (Q j).filter fun a => label a ∉ H
  let r (a : Occ n E) := a.1
  let L (j : Fin n) := (T j).image r
  have pick (j i : Fin n) : ∃ x, i ∈ L j → (⟨i,x⟩ : Occ n E) ∈ T j := by
    by_cases h : i ∈ L j
    · obtain ⟨⟨u,x⟩,mem,eq⟩ := mem_image.mp h
      change u = i at eq
      subst u
      exact ⟨x,fun _ => mem⟩
    exact ⟨e,fun hi => (h hi).elim⟩
  choose O chosen using pick
  have cell (j : Fin n) {i : Fin n} {x : E} (hx : (⟨i,x⟩ : Occ n E) ∈ T j) :
      i ∈ L j ∧ O j i = x := by
    have hi : i ∈ L j := mem_image_of_mem r hx
    have eq := rainbow j (chosen j i hi) hx rfl
    exact ⟨hi,congrArg label eq⟩
  have fixed (i : Fin n) : (taken L i).image (fun j => O j i) = B i \ H := by
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨mem,out⟩ := mem_filter.mp (chosen j i (mem_taken.mp hj))
      exact mem_sdiff.mpr ⟨(mem_sigma.mp (part.1 j mem)).2,out⟩
    intro hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    obtain ⟨j,hj,_⟩ := part.2 ⟨i,x⟩ (mem_sigma.mpr ⟨mem_univ _,mem⟩)
    obtain ⟨hi,eq⟩ := cell j (i := i) (x := x) (mem_filter.mpr ⟨hj,out⟩)
    exact mem_image.mpr ⟨j,mem_taken.mpr hi,eq⟩
  refine ⟨L,O,?_,?_,?_,?_,sizes⟩
  · intro j
    ext x
    constructor
    · intro hx
      obtain ⟨mem,out⟩ := mem_sdiff.mp hx
      obtain ⟨⟨i,y⟩,hy,rfl⟩ := mem_image.mp mem
      obtain ⟨hi,eq⟩ := cell j (i := i) (x := y) (mem_filter.mpr ⟨hy,out⟩)
      exact mem_image.mpr ⟨i,hi,eq⟩
    intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨mem,out⟩ := mem_filter.mp (chosen j i hi)
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ mem,out⟩
  · intro j i hi l hl same
    exact congrArg r (inj j (mem_filter.mp (chosen j i hi)).1
      (mem_filter.mp (chosen j l hl)).1 same)
  · intro i
    rw [fixed,sdiff_union_inter]
  intro i
  have one : Set.InjOn (fun j => O j i) ↑(taken L i) := by
    intro j hj l hl same
    have a := (mem_filter.mp (chosen j i (mem_taken.mp hj))).1
    have b := (mem_filter.mp (chosen l i (mem_taken.mp hl))).1
    change O j i = O l i at same
    rw [← same] at b
    exact (part.2 _ (part.1 j a)).unique a b
  rw [← card_image_iff.mpr one,fixed,card_sdiff_add_card_inter,sizes]

/-- The no-exceptional-row branch of Part I.1. The matroid can have
arbitrarily short circuits. -/
theorem permissionGrid (ext : TriangleThreshold N) (high : 2*N ≤ n) (large : 1000000 ≤ n)
    (hm : 0 < m) (scale : 12*Real.log n/n ≤ 1/(m:ℝ))
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (upper : 100*H.card ≤ 101*n) (lower : 99*n ≤ 100*H.card)
    (highfreq : ∀ x ∈ H, n-n/100 ≤ freq B x)
    (few : ∀ i, (B i \ H).card ≤ n/100)
    (small : ∀ i, 400*(B i \ H).card ≤ m) : Full M B := by
  obtain ⟨Q,part,ok⟩ := permissionPartition large hm scale rk rows small
  obtain ⟨L,O,h⟩ := outsideRows (by omega) (fun i => baseSize rk (rows i))
    part (fun j => (ok j).1) (fun j => (ok j).2.2.1)
  let R (i : Fin n) := B i ∩ H
  let C (j : Fin n) := (Q j).image label ∩ H
  let S (j : Fin n) := (Q j).image label \ H
  have g : PartialRows B R S O L := h
  have count (j : Fin n) : (C j).card + (S j).card = n := by
    unfold C S
    rw [add_comm,card_sdiff_add_card_inter]
    exact baseSize rk (ok j).2.1
  have col (j : Fin n) : (vacantCol L j).card = (C j).card := by
    have := g.colCount j
    have := count j
    omega
  have many (j : Fin n) : n - n/100 ≤ (C j).card := by
    have s : S j ⊆ ((Q j).filter fun a => label a ∉ H).image label := by
      intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      obtain ⟨z,hz,rfl⟩ := mem_image.mp a
      exact mem_image_of_mem _ (mem_filter.mpr ⟨hz,b⟩)
    have le := (card_le_card s).trans (card_image_le.trans (ok j).2.2.2)
    have := count j
    omega
  have long (i : Fin n) : n - n/100 ≤ (R i).card := by
    have eq := card_sdiff_add_card_inter (B i) H
    rw [baseSize rk (rows i)] at eq
    have := few i
    unfold R
    omega
  have all : univ.filter (fun i => (R i).Nonempty) = univ :=
    filter_true_of_mem fun i _ => card_pos.mp (by have := long i; omega)
  have same (x : E) : freq R x = freq C x := by
    by_cases hx : x ∈ H
    · simpa [freq,R,C,hx] using (allocatedFrequency part (fun j => (ok j).1) x).symm
    simp [freq,R,C,hx]
  have hi (x : E) (hx : x ∈ H) : n-n/100 ≤ freq R x := by
    simpa [freq,R,hx] using highfreq x hx
  let e := (Fintype.equivFinOfCardEq (α := ↥H) (Fintype.card_coe H)).symm
  have inside (i : Fin n) : R i ⊆ H := inter_subset_right
  have inC (j : Fin n) : C j ⊆ H := inter_subset_right
  have active : 99*n ≤ 100*(univ.filter (fun i => (R i).Nonempty)).card := by
    rw [all,card_univ,Fintype.card_fin]
    omega
  have cover := decomposeRequests ext high e upper lower active inside inC
    g.rowCount col (fun i _ => long i) many hi same
  obtain ⟨G,keep,gr,gc⟩ := fillVacancies O e inside inC cover
  have base (j : Fin n) : M.IsBase (↑(C j ∪ S j) : Set E) := by
    unfold C S
    rw [union_comm,sdiff_union_inter]
    exact (ok j).2.1
  exact ⟨G,g.readGrid rk base keep gr gc⟩

end RotaHighGirth.Growing
