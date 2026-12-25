module
public import RotaHighGirth.GrowingPermissionGrid
public import RotaHighGirth.GrowingConcentrated
public import RotaHighGirth.GrowingExact
public import RotaHighGirth.MarkedBases

/-! Part F with no exceptional rows. The placement bound holds for
a linear number of infrequent entries per row and requires no girth hypothesis. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation RotaSmallExcess RotaRectangular.Capacity
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B : Fin n → Finset E} {H : Finset E}

theorem regularPartition (pos : 0 < n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (small : ∀ i, 200*(B i \ H).card ≤ n) :
    ∃ Q : Fin n → Finset (Occ n E), Partition (pool B) Q ∧
      ∀ j, Set.InjOn (label (n := n) (E := E)) ↑(Q j) ∧ M.IsBase (↑((Q j).image label) : Set E) ∧
        Set.InjOn (fun a : Occ n E => a.1) ↑((Q j).filter fun a => label a ∉ H) ∧
        ((Q j).filter fun a => label a ∉ H).card ≤ n/100 := by
  let e (i) := (Fintype.equivFinOfCardEq (α := ↥(B i))
    ((Fintype.card_coe _).trans (baseSize rk (rows i)))).symm
  let π (p : Fin n × Fin n) := (e p.1 p.2).val
  let a (p : Fin n × Fin n) : Occ n E := ⟨p.1,π p⟩
  have inj : Function.Injective a := by
    rintro ⟨i,k⟩ ⟨j,l⟩ eq
    have eq₁ : i = j := congrArg Sigma.fst eq
    subst j
    have same : π (i,k) = π (i,l) := congrArg label eq
    exact Prod.ext rfl ((e i).injective (Subtype.ext same))
  have rng (i) : Set.range (fun k => π (i,k)) = ↑(B i) := by
    ext x
    exact ⟨fun ⟨k,eq⟩ => eq ▸ (e i k).property,fun hx =>
      ⟨(e i).symm ⟨x,hx⟩,by simp [π]⟩⟩
  let marks := univ.filter (fun p => π p ∉ H)
  have cap (i) : Marked.count marks (row n i) ≤ n/200 := by
    apply le_trans _ (show (B i \ H).card ≤ n/200 by have := small i; omega)
    apply card_le_card_of_injOn π
    · intro z hz
      obtain ⟨ri,m⟩ := mem_inter.mp hz
      rw [← mem_row.mp ri]
      exact mem_sdiff.mpr ⟨(e z.1 z.2).property,(mem_filter.mp m).2⟩
    intro z hz w hw same
    apply inj
    have eq := (mem_row.mp (mem_inter.mp hz).1).trans (mem_row.mp (mem_inter.mp hw).1).symm
    simp [a,eq,same]
  obtain ⟨T,part,ok⟩ := Marked.markedBases M π rk (fun i => by rw [rng]; exact rows i)
    pos (by omega) cap
  let Q (j) := (T j).image a
  refine ⟨Q,⟨?_,?_⟩,?_⟩
  · intro j z hz
    obtain ⟨p,_,rfl⟩ := mem_image.mp hz
    exact mem_sigma.mpr ⟨mem_univ _,(e p.1 p.2).property⟩
  · rintro ⟨i,x⟩ hx
    obtain ⟨l,eq⟩ := (rng i).symm ▸ (show x ∈ (B i : Set E) from (mem_sigma.mp hx).2)
    obtain ⟨j,hj,un⟩ := part.2 (i,l) (mem_univ _)
    have g : a (i,l) = ⟨i,x⟩ := by simp [a,eq]
    refine ⟨j,mem_image.mpr ⟨_,hj,g⟩,?_⟩
    intro u hu
    obtain ⟨v,hv,z⟩ := mem_image.mp hu
    exact un u (inj (z.trans g.symm) ▸ hv)
  intro j
  obtain ⟨_,sep,sz,one,base⟩ := ok j
  have filt : ((Q j).filter fun z => label z ∉ H) = (T j ∩ marks).image a := by
    ext z
    constructor
    · intro hz
      obtain ⟨h,out⟩ := mem_filter.mp hz
      obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨p,mem_inter.mpr ⟨hp,mem_filter.mpr ⟨mem_univ _,out⟩⟩,rfl⟩
    intro hz
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_inter.mp hp).1,
      (mem_filter.mp (mem_inter.mp hp).2).2⟩
  rw [filt]
  refine ⟨?_,?_,?_,card_image_le.trans (sz.trans (by omega))⟩
  · intro x hx y hy same
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    exact congrArg a (one hz hw same)
  · unfold Q
    rw [image_image,coe_image]
    exact base
  intro x hx y hy same
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hx
  obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
  exact congrArg a (sep hz hw same)

theorem regularGrid (ext : TriangleThreshold N) (high : 2*N ≤ n) (large : 1000000 ≤ n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (upper : 100*H.card ≤ 101*n) (lower : 99*n ≤ 100*H.card)
    (highfreq : ∀ x ∈ H, n-n/100 ≤ freq B x)
    (small : ∀ i, 200*(B i \ H).card ≤ n) : Full M B := by
  have few (i) : (B i \ H).card ≤ n/100 := by have := small i; omega
  obtain ⟨Q,part,ok⟩ := regularPartition (by omega) rk rows small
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
