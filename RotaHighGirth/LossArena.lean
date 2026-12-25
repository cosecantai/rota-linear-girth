module
public import RotaHighGirth.LossDepth

/-! Occurrence-level accounting. A free occurrence of a source column can
be exchanged with the unique free occurrence of the same row in a target. -/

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

structure Arena (M : Matroid E) (U : Finset E) (k : ℕ) (A C F : Fin n → Finset E)
    (row : E → Fin n) : Prop where
  law : Law M U n k
  size : ∀ j, (C j).card = n
  sub : ∀ j, C j ⊆ U
  sep : ∀ j i, j ≠ i → Disjoint (C j) (C i)
  free : ∀ j, F j ⊆ C j
  fixed : ∀ j, (C j \ F j).card ≤ 3*k
  ind : ∀ j, M.Indep (↑(C j \ F j) : Set E)
  unique : ∀ j, Set.InjOn row ↑(F j)
  old : ∀ j, ∀ x ∈ F j, x ∈ A (row x)
  cap : ∀ i, (A i).card ≤ n
  home : ∀ i, ∀ x ∈ A i, row x = i ∧ ∃ j, x ∈ F j

def mates (F : Fin n → Finset E) (row : E → Fin n) (x : E) :=
  univ.filter fun j => row x ∈ (F j).image row

omit [DecidableEq E] in
theorem memMates : j ∈ mates F row x ↔ ∃ y ∈ F j, row y = row x := by simp [mates]

theorem Arena.many (h : Arena M U k A C F row) (j : Fin n) :
    n ≤ (F j).card + 3*k := by
  have eq := card_sdiff_add_card_eq_card (h.free j)
  rw [h.size] at eq
  have := h.fixed j
  omega

theorem Arena.le (h : Arena M U k A C F row) (j : Fin n) :
    (F j).card ≤ n := (card_le_card (h.free j)).trans_eq (h.size j)

theorem Arena.sepFree (h : Arena M U k A C F row) (j i : Fin n) (ne : j ≠ i) :
    Disjoint (F j) (F i) := (h.sep j i ne).mono (h.free j) (h.free i)

theorem Arena.mateSize (h : Arena M U k A C F row) (x : E) :
    (A (row x)).card ≤ (mates F row x).card := by
  let : Nonempty (Fin n) := ⟨row x⟩
  choose g good using (fun y hy => (h.home (row x) y hy).2)
  let f (y : E) := if a : y ∈ A (row x) then g y a else (Classical.arbitrary (Fin n))
  have ok (y) (hy : y ∈ A (row x)) : y ∈ F (f y) := by simpa [f,hy] using good y hy
  apply card_le_card_of_injOn f
  · intro y hy
    exact memMates.mpr ⟨y,ok y hy,(h.home _ _ hy).1⟩
  intro y hy z hz eq
  exact h.unique (f z) (eq ▸ ok y hy) (ok z hz)
    ((h.home _ _ hy).1.trans (h.home _ _ hz).1.symm)

theorem Arena.cross (h : Arena M U k A C F row) (j i : Fin n) :
    n ≤ ((F j).filter fun x => i ∈ mates F row x).card + 6*k := by
  have eq : (F j).image row ∩ (F i).image row =
      ((F j).filter fun x => i ∈ mates F row x).image row := by
    ext u
    constructor
    · intro hu
      obtain ⟨a,b⟩ := mem_inter.mp hu
      obtain ⟨x,m,rfl⟩ := mem_image.mp a
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨m,memMates.mpr (mem_image.mp b)⟩,rfl⟩
    intro hu
    obtain ⟨x,m,rfl⟩ := mem_image.mp hu
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_filter.mp m).1,
      mem_image.mpr (memMates.mp (mem_filter.mp m).2)⟩
  have lhs := card_union_add_card_inter ((F j).image row) ((F i).image row)
  have ub : ((F j).image row ∪ (F i).image row).card ≤ n :=
    (card_le_univ _).trans_eq (Fintype.card_fin n)
  rw [eq,card_image_of_injOn (h.unique j),card_image_of_injOn (h.unique i)] at lhs
  have less := card_image_le (f:=row) (s:=(F j).filter fun x => i ∈ mates F row x)
  have j1 := h.many j
  have i1 := h.many i
  omega

theorem Arena.shortExclusions (h : Arena M U k A C F row) (x : E) (xu : x ∈ U) :
    (univ.filter fun j => ∃ T ⊆ C j, T.card ≤ n/(3*(k+2)) ∧ x ∈ M.closure T).card ≤ k+1 := by
  let D := univ.filter fun j => ∃ T ⊆ C j, T.card ≤ n/(3*(k+2)) ∧ x ∈ M.closure T
  have get (j) : ∃ T ⊆ C j, T.card ≤ n/(3*(k+2)) ∧ (j ∈ D → x ∈ M.closure T) := by
    by_cases e : j ∈ D
    · obtain ⟨T,sub,size,mem⟩ := (mem_filter.mp e).2
      exact ⟨T,sub,size,fun _ => mem⟩
    exact ⟨∅,empty_subset _,by simp,by simp [e]⟩
  choose T sub sz mem using get
  exact h.law.short xu D T mem (fun j _ => (sub j).trans (h.sub j))
    (fun j _ => sz j) (fun i _ j _ ne => (h.sep i j ne).mono (sub i) (sub j))

end RotaHighGirth.Growing.Loss
