module
public import RotaHighGirth.LossApply

/-! Relate the occurrence sets used by the search to actual filled columns. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}
variable {b L : ℕ} {U : Finset E}
  {A C F Y R : Fin n → Finset E} {row : E → Fin n}
  {x y : E} {S : Finset (Fin n)}

variable {O D : Fin n → Fin n → E} {a : ℝ} {i : Fin n}

def freeCells (B P : Fin n → Finset E) (O : Fin n → Fin n → E) (j : Fin n) :=
  (vacant B P j).image (O j)

def whole (B P : Fin n → Finset E) (O : Fin n → Fin n → E) (j : Fin n) :=
  P j ∪ freeCells B P O j

def Owner (B : Fin n → Finset E) (row : E → Fin n) := ∀ i, ∀ x ∈ B i, row x = i

theorem Frozen.owner (h : Frozen M B P k a) (np : 0 < n) : ∃ row, Owner B row := by
  let r (x : E) := if t : ∃ i, x ∈ B i then t.choose else ⟨0,np⟩
  refine ⟨r,fun i x hx => ?_⟩
  have ex : ∃ i, x ∈ B i := ⟨i,hx⟩
  simp only [r,dite_eq_left ex]
  by_contra ne
  exact disjoint_left.mp (h.sep _ _ ne) ex.choose_spec hx

theorem Frozen.law (h : Frozen M B P k a) (rk : M.eRank = n)
    (rows : ∀ i, M.IsBase (B i)) (np : 0 < n) : Law M (univ.biUnion B) n k := by
  refine ⟨rk,?_,?_,?_,h.loss⟩
  · exact (h.rows ⟨0,np⟩).symm.le.trans (card_le_card (subset_biUnion_of_mem B (mem_univ _)))
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact (rows i).subset_ground hi
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  have single : ({x} : Finset E) ⊆ B i := singleton_subset_iff.mpr hi
  exact (rank_indep.mpr ((rows i).indep.subset (coe_subset.mpr single))).trans (card_singleton _)

theorem Filled.inRow (f : Filled B P O) (vac : i ∈ vacant B P j) :
    O j i ∈ available B P i := by
  rw [← (f i).2]
  exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,vac⟩,rfl⟩

theorem Filled.index (f : Filled B P O) (r : Owner B row) (vac : i ∈ vacant B P j) :
    row (O j i) = i := r _ _ (mem_sdiff.mp (f.inRow vac)).1

theorem Filled.inj (f : Filled B P O) (r : Owner B row) (j : Fin n) :
    Set.InjOn (O j) ↑(vacant B P j) := by
  intro i hi l hl eq
  exact (f.index r hi).symm.trans ((congrArg row eq).trans (f.index r hl))

theorem Filled.outside (f : Filled B P O) (j i) : Disjoint (P j) (freeCells B P O i) := by
  apply disjoint_left.mpr
  intro x hx gx
  obtain ⟨l,hl,rfl⟩ := mem_image.mp gx
  exact (mem_sdiff.mp (f.inRow hl)).2 (mem_biUnion.mpr ⟨j,mem_univ _,hx⟩)

theorem Filled.fixed (f : Filled B P O) (j) :
    whole B P O j \ freeCells B P O j = P j := by
  ext x
  by_cases hx : x ∈ P j
  · simp [whole,hx,disjoint_left.mp (f.outside j j) hx]
  simp [whole,hx]

theorem Frozen.vacantSize (h : Frozen M B P k a) (j) :
    (P j).card + (vacant B P j).card = n := by
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => P j ∩ B i) :=
    fun i _ l _ ne => (h.sep i l ne).mono inter_subset_right inter_subset_right
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => show
      (P j ∩ B i).card + (if (P j ∩ B i).card = 0 then 1 else 0) = 1 by
    have := h.single j i; split <;> omega)
  have total : (univ.biUnion fun i => P j ∩ B i) = P j := by
    ext x
    simp only [mem_biUnion,mem_univ,true_and,mem_inter]
    exact ⟨fun ⟨_,g,_⟩ => g,fun g => by
      obtain ⟨i,_,m⟩ := mem_biUnion.mp (h.sub j g)
      exact ⟨i,g,m⟩⟩
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,← card_biUnion dis,total] at eq
  simpa [vacant] using eq

theorem Filled.freeDisjoint (f : Filled B P O) (r : Owner B row)
    (ne : j ≠ i) : Disjoint (freeCells B P O j) (freeCells B P O i) := by
  apply disjoint_left.mpr
  intro x hx hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,eq⟩ := mem_image.mp hz
  have same := (f.index r hv).symm.trans ((congrArg row eq).trans (f.index r hu))
  subst v
  exact ne ((f u).1 (mem_filter.mpr ⟨mem_univ _,hu⟩) (mem_filter.mpr ⟨mem_univ _,hv⟩) eq.symm)

theorem Filled.arena (f : Filled B P O) (h : Frozen M B P k a) (r : Owner B row)
    (law : Law M (univ.biUnion B) n k) :
    Arena M (univ.biUnion B) k (available B P) (whole B P O) (freeCells B P O) row := by
  refine ⟨law,?_,?_,?_,fun _ => subset_union_right,?_,?_,?_,?_,?_,?_⟩
  · intro j
    rw [whole,card_union_of_disjoint (f.outside _ _),freeCells,card_image_of_injOn (f.inj r _)]
    exact h.vacantSize _
  · intro j
    apply union_subset (h.sub _)
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨i,mem_univ _,(mem_sdiff.mp (f.inRow hi)).1⟩
  · intro j i ne
    rw [whole,whole,disjoint_union_left,disjoint_union_right,disjoint_union_right]
    exact ⟨⟨h.distinct _ _ ne,f.outside _ _⟩,⟨(f.outside _ _).symm,f.freeDisjoint r ne⟩⟩
  · intro j; rw [f.fixed]; exact h.cap _
  · intro j; rw [f.fixed]; exact h.ind _
  · intro j x hx y hy eq
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
    rw [f.index r hu,f.index r hv] at eq
    rw [eq]
  · intro j x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    rw [f.index r hu]
    exact f.inRow hu
  · intro i
    exact (card_le_card (show available B P i ⊆ B i from sdiff_subset)).trans_eq (h.rows _)
  intro i x hx
  refine ⟨r _ _ (mem_sdiff.mp hx).1,?_⟩
  rw [← (f i).2] at hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
  exact ⟨j,mem_image_of_mem _ (mem_filter.mp hj).2⟩

end RotaHighGirth.Growing.Loss
