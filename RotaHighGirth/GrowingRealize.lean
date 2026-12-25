module
public import RotaHighGirth.GrowingVacancies
public import RotaHighGirth.GrowingPartial

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open RotaSmallExcess

theorem PartialRows.rowCount (h : PartialRows B R S O L) (i : Fin n) :
    (vacantRow L i).card = (R i).card := by
  have eq := card_filter_add_card_filter_not (s := univ) (fun j => i ∈ L j)
  rw [card_univ,Fintype.card_fin] at eq
  have a := h.sizes i
  unfold taken at a
  unfold vacantRow
  omega

theorem PartialRows.colCount (h : PartialRows B R S O L) (j : Fin n) :
    (vacantCol L j).card + (S j).card = n := by
  rw [h.col,card_image_iff.mpr (h.inj j)]
  have := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ L j)
  rw [filter_mem_eq_inter,univ_inter,card_univ,Fintype.card_fin] at this
  exact (Nat.add_comm ..).trans this

theorem PartialRows.poolSize (h : PartialRows B R S O L) :
    (pool R).card = ∑ j, (n - (S j).card) := by
  rw [poolCard]
  calc
    _ = ∑ i, (vacantRow L i).card := sum_congr rfl fun i _ => (h.rowCount i).symm
    _ = ∑ j, (vacantCol L j).card := countEdges univ univ (fun i j => i ∉ L j)
    _ = _ := sum_congr rfl fun j _ => by have := h.colCount j; omega

/-- A partial placement actually realizes the remaining requests if a
row and column of demands are both supplied for each vacant cell. -/
theorem PartialRows.readGrid (h : PartialRows B R S O L) (rk : M.eRank = n)
    (base : ∀ j, M.IsBase (↑(C j ∪ S j) : Set E))
    {G : Fin n → Fin n → E} (keep : Keeps L O G)
    (row : ∀ i, (vacantRow L i).image (fun j => G j i) = R i)
    (col : ∀ j, (vacantCol L j).image (G j) = C j) :
    Proper B G ∧ ∀ j, M.IsBase (cols G j) := by
  have allCol (j : Fin n) : cols G j = C j ∪ S j := by
    have split : (univ : Finset (Fin n)) = vacantCol L j ∪ L j := by
      ext i
      by_cases h : i ∈ L j <;> simp [vacantCol,h]
    have held : (L j).image (G j) = (L j).image (O j) :=
      image_congr (fun i hi => keep j hi)
    rw [cols,split,image_union,col,held,h.col]
  have allBase (j : Fin n) : M.IsBase (cols G j) := by rw [allCol]; exact base j
  refine ⟨⟨?_,?_⟩,allBase⟩
  · intro j
    have eq : (univ.image (G j)).card = (univ : Finset (Fin n)).card := by
      rw [card_univ,Fintype.card_fin]
      exact baseSize rk (allBase j)
    exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he
  · intro i
    have split : (univ : Finset (Fin n)) = taken L i ∪ vacantRow L i := by
      ext j
      by_cases h : i ∈ L j <;> simp [vacantRow,h]
    have held : (taken L i).image (fun j => G j i) = (taken L i).image (fun j => O j i) :=
      image_congr (fun j hj => keep j (mem_taken.mp hj))
    rw [split,image_union,row,held,h.row]

/-- Density conditions on the unfilled entries, independent of the
matroid or the way in which the column bases were obtained. -/
structure DenseRemainder (R S : Fin n → Finset E) (H : Finset E) : Prop where
  inside : ∀ i, R i ⊆ H
  upper : 100*H.card ≤ 101*n
  lower : 99*n ≤ 100*H.card
  many : 99*n ≤ 100*(univ.filter fun i => (R i).Nonempty).card
  rows : ∀ i, (R i).Nonempty → n - n/100 ≤ (R i).card
  columns : ∀ j, (S j).card ≤ n/100
  counts : ∀ x ∈ H, n - n/100 ≤ freq R x

/-- The post-partition step of Part I.6. Triangle decomposition may
change which copy of a repeated label supplies a particular column.
It never changes which elements are taken from each prescribed row. -/
theorem PartialRows.realize (h : PartialRows B R S O L)
    (ext : TriangleThreshold N) (large : 2*N ≤ n)
    (rk : M.eRank = n) (dense : DenseRemainder R S H)
    {Q : Fin n → Finset (Occ n E)} (part : Partition (pool R) Q)
    (ok : ∀ j, Set.InjOn (label (E := E) (n := n)) ↑(Q j) ∧
      Disjoint ((Q j).image label) (S j) ∧ M.IsBase (↑((Q j).image label ∪ S j) : Set E)) :
    ∃ G, Proper B G ∧ (∀ j, M.IsBase (cols G j)) ∧ Keeps L O G := by
  let C (j : Fin n) := (Q j).image label
  let e := (Fintype.equivFinOfCardEq (α := ↥H) (Fintype.card_coe H)).symm
  have inside (j : Fin n) : C j ⊆ H :=
    (image_mono label (part.1 j)).trans (poolLabels dense.inside)
  have count (j : Fin n) : (C j).card + (S j).card = n := by
    rw [← card_union_of_disjoint (ok j).2.1]
    exact baseSize rk (ok j).2.2
  have col (j : Fin n) : (vacantCol L j).card = (C j).card := by
    have := h.colCount j
    have := count j
    omega
  have many (j : Fin n) : n-n/100 ≤ (C j).card := by
    have := dense.columns j
    have := count j
    omega
  have same (x : E) : freq R x = freq C x :=
    (allocatedFrequency part (fun j => (ok j).1) x).symm
  have cover := decomposeRequests ext large e dense.upper dense.lower dense.many
    dense.inside inside h.rowCount col dense.rows many dense.counts same
  obtain ⟨G,keep,gr,gc⟩ := fillVacancies O e dense.inside inside cover
  obtain ⟨pg,bg⟩ := h.readGrid rk (fun j => (ok j).2.2) keep gr gc
  exact ⟨G,pg,bg,keep⟩

end RotaHighGirth.Growing
