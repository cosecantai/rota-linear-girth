module
public import RotaHighGirth.EPadded

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid RotaAllocation RotaRectangular RotaRectangular.Capacity Arrange
open scoped Classical
variable {E : Type*} [DecidableEq E] {n h m r q a : ℕ} {B : Fin n → Finset E}
  {ρ : Finset E → ℕ} {F : Finset E}
variable {D : Finset (Fin n)} {V : Fin n → Finset E} {b : ℕ}

structure Block (ρ : Finset E → ℕ) (F : Finset E) (D : Finset (Fin n))
    (V : Fin n → Finset E) (O : Grid n E) (L : Fin n → Finset (Fin n)) (b : ℕ) : Prop where
  domain : ∀ j, ∀ i ∈ L j, i ∈ D ∧ j ∈ D
  col : ∀ j, Set.InjOn (O j) (L j)
  row : ∀ i, Set.InjOn (fun j => O j i) (taken L i)
  read : ∀ i ∈ D, (taken L i).image (fun j => O j i) = V i
  width : ∀ j, (L j).card ≤ b
  span : ∀ j ∈ D, ρ (F ∪ (L j).image (O j)) = n

theorem blockOfPadded [Fintype E] [Nonempty E] (law : RankLaw ρ) (full : ρ univ = n)
    (pos : 0 < D.card) (size : r = n - ρ F + a) (width : 3*r ≤ D.card)
    (pad : ∀ i ∈ D, ∃ Z : Finset E, V i ⊆ Z ∧ Z ⊆ F ∪ V i ∧ Z.card = r ∧ ρ (F ∪ Z) = n) :
    ∃ O L, Block ρ F D V O L r := by
  let e := (Fintype.equivFinOfCardEq (α := ↥D) (Fintype.card_coe D)).symm
  let f (i : Fin D.card) := (e i).val
  have fi : Function.Injective f := fun _ _ eq => e.injective (Subtype.ext eq)
  have fm (i) : f i ∈ D := (e i).property
  choose Z hz using fun i => pad (f i) (fm i)
  let g (i) := (Fintype.equivFinOfCardEq (α := ↥(Z i))
    ((Fintype.card_coe _).trans (hz i).2.2.1)).symm
  let π (p : Fin D.card × Fin r) := (g p.1 p.2).val
  have dec {x y : Fin D.card × Fin r} (eq : x.1 = y.1) (same : π x = π y) : x = y := by
    rcases x with ⟨i,k⟩
    rcases y with ⟨j,l⟩
    change i = j at eq
    subst j
    exact Prod.ext rfl ((g i).injective (Subtype.ext same))
  have lab (i) : (row r i).image π = Z i := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨j,l⟩,hj,rfl⟩ := mem_image.mp hx
      have : j = i := mem_row.mp hj
      subst j
      exact (g i l).property
    intro hx
    exact mem_image.mpr ⟨(i,(g i).symm ⟨x,hx⟩),mem_row.mpr rfl,by simp [π]⟩
  obtain ⟨Q,part,ok⟩ := paddedPartition law full π pos size (fun i => by
    rw [lab];exact (hz i).2.2) width
  let T (j : Fin n) := if hj : j ∈ D then Q (e.symm ⟨j,hj⟩) else ∅
  have tf (j) : T (f j) = Q j := by
    simp [T,f]
  have lookup (j) {p} (hp : p ∈ T j) : ∃ u, j = f u ∧ p ∈ Q u := by
    by_cases hj : j ∈ D
    · exact ⟨e.symm ⟨j,hj⟩,by simp [f],by simpa [T,hj] using hp⟩
    simp [T,hj] at hp
  let u (p : Fin D.card × Fin r) := f p.1
  let W (j) := (T j).filter fun p => π p ∈ V (u p)
  let L (j) := (W j).image u
  have pick (j i) : ∃ x, ∀ p ∈ W j, u p = i → π p = x := by
    by_cases hi : i ∈ L j
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp hi
      obtain ⟨a,rfl,ha⟩ := lookup j (mem_filter.mp hp).1
      refine ⟨π p,fun q hq eq => congrArg π ((ok a).2.1 ?_ ha (fi eq))⟩
      simpa only [tf,mem_coe] using (mem_filter.mp hq).1
    exact ⟨Classical.arbitrary E,fun p hp eq => (hi (mem_image.mpr ⟨p,hp,eq⟩)).elim⟩
  choose O read using pick
  have cell {j i} (h : i ∈ L j) : ∃ p ∈ T j, u p = i ∧ π p = O j i ∧ O j i ∈ V i := by
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have a := read j _ p hp rfl
    exact ⟨p,(mem_filter.mp hp).1,rfl,a,a ▸ (mem_filter.mp hp).2⟩
  refine ⟨O,L,?_,?_,?_,?_,?_,?_⟩
  · intro j i hi
    obtain ⟨p,hp,rfl,_⟩ := cell hi
    obtain ⟨a,rfl,_⟩ := lookup j hp
    exact ⟨fm _,fm _⟩
  · intro j i hi l hl eq
    obtain ⟨p,hp,rfl,ep,_⟩ := cell hi
    obtain ⟨q,hq,rfl,eq',_⟩ := cell hl
    obtain ⟨a,rfl,ha⟩ := lookup j hp
    rw [tf] at hq
    exact congrArg u ((ok a).2.2.1 ha hq (ep.trans (eq.trans eq'.symm)))
  · intro i j hj l hl same
    obtain ⟨p,hp,ip,ep,_⟩ := cell (mem_taken.mp hj)
    obtain ⟨q,hq,iq,eq',_⟩ := cell (mem_taken.mp hl)
    have pq := dec (fi (ip.trans iq.symm)) (ep.trans (same.trans eq'.symm))
    subst q
    obtain ⟨a,rfl,ha⟩ := lookup j hp
    obtain ⟨b,rfl,hb⟩ := lookup l hq
    exact congrArg f ((part.2 p (mem_univ _)).unique ha hb)
  · intro i hi
    ext x
    constructor
    · intro hx
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
      obtain ⟨_,_,_,_,hv⟩ := cell (mem_taken.mp hj)
      exact hv
    intro hx
    let a := e.symm ⟨i,hi⟩
    have eq : f a = i := by simp [f,a]
    have h : x ∈ (row r a).image π := by rw [lab];apply (hz a).1; rwa [eq]
    obtain ⟨p,hp,rfl⟩ := mem_image.mp h
    have id : u p = i := (congrArg f (mem_row.mp hp)).trans eq
    obtain ⟨j,hj,_⟩ := part.2 p (mem_univ _)
    have hw : p ∈ W (f j) := mem_filter.mpr ⟨by rwa [tf],by rwa [id]⟩
    exact mem_image.mpr ⟨f j,mem_taken.mpr (mem_image.mpr ⟨p,hw,id⟩),(read _ _ p hw id).symm⟩
  · intro j
    apply card_image_le.trans
    apply (card_le_card (filter_subset _ _)).trans
    unfold T
    split
    · exact (ok _).1.le
    simp
  intro j hj
  let a := e.symm ⟨j,hj⟩
  have id : j = f a := by simp [f,a]
  refine le_antisymm ((law.mono (subset_univ _)).trans_eq full)
    ((ok a).2.2.2.symm.trans_le (law.mono (union_subset subset_union_left ?_)))
  intro x hx
  obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
  have hz' : π p ∈ F ∪ V (u p) := (hz p.1).2.1 (g p.1 p.2).property
  rcases mem_union.mp hz' with inF|hv
  · exact mem_union_left _ inF
  have hw : p ∈ W j := mem_filter.mpr ⟨by rw [id,tf];exact hp,hv⟩
  exact mem_union_right _ (mem_image.mpr
    ⟨u p,mem_image_of_mem u hw,(read j _ p hw rfl).symm⟩)

end RotaHighGirth.Growing.ESpread
