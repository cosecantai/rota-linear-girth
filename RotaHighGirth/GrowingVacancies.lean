module
public import RotaHighGirth.GrowingPool
public import RotaHighGirth.GrowingTriangles

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open RotaSmallExcess

def vacantRow (L : Fin n → Finset (Fin n)) (i : Fin n) :=
  univ.filter fun j => i ∉ L j

def vacantCol (L : Fin n → Finset (Fin n)) (j : Fin n) :=
  univ.filter fun i => i ∉ L j

/-- The finite indices keep the tripartite graph small even on an
arbitrary matroid ground type. -/
def requests (L : Fin n → Finset (Fin n)) (R C : Fin n → Finset E)
    (e : Fin H.card ≃ ↥H) : Graph (Fin n) (Fin n) (Fin H.card) where
  xy i j := i ∉ L j
  xz i x := (e x : E) ∈ R i
  yz j x := (e x : E) ∈ C j

theorem numAsCard {X : Type} [Fintype X] (p : X → Prop) [DecidablePred p] :
    num p = (univ.filter p).card := by
  rw [← num_subtype p, Fintype.card_subtype]

theorem encodedCard (e : Fin H.card ≃ ↥H) (sub : X ⊆ H) :
    num (fun x => (e x : E) ∈ X) = X.card := by
  let f (x : Fin H.card) := (e x : E)
  let T := univ.filter fun x => f x ∈ X
  have inj : Function.Injective f := Subtype.coe_injective.comp e.injective
  have eq : T.image f = X := by
    ext y
    constructor
    · intro hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (mem_filter.mp hx).2
    · intro hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,sub hy⟩
      have v : f x = y := congrArg Subtype.val hx
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_univ _,v.symm ▸ hy⟩,v⟩
  rw [numAsCard]
  change T.card = X.card
  rw [← card_image_of_injective T inj,eq]

/-- Only rows with vacancies participate. All columns and all remaining
labels participate. The proof allows different numbers of vertices. -/
theorem decomposeRequests (ext : TriangleThreshold N) (large : 2*N ≤ n)
    (e : Fin H.card ≃ ↥H) (upper : 100*H.card ≤ 101*n) (lower : 99*n ≤ 100*H.card)
    (many : 99*n ≤ 100*(univ.filter fun i => (R i).Nonempty).card)
    (rsub : ∀ i, R i ⊆ H) (csub : ∀ j, C j ⊆ H)
    (row : ∀ i, (vacantRow L i).card = (R i).card)
    (col : ∀ j, (vacantCol L j).card = (C j).card)
    (rhi : ∀ i, (R i).Nonempty → n - n/100 ≤ (R i).card)
    (chi : ∀ j, n - n/100 ≤ (C j).card)
    (bhi : ∀ x ∈ H, n - n/100 ≤ freq R x) (same : ∀ x, freq R x = freq C x) :
    Decomposes (requests L R C e) := by
  apply unequalTriangles ext large _ (fun i => (R i).Nonempty)
    (fun _ => True) (fun _ => True)
  · simp
  · simp
  · simpa using upper
  · rw [numAsCard]
    exact many
  · simp only [num_one,Fintype.card_fin]; omega
  · simpa using lower
  have rx (i : Fin n) : num ((requests L R C e).xy i) = (R i).card := by
    exact (numAsCard (fun j => i ∉ L j)).trans (row i)
  have cx (j : Fin n) : num (fun i => (requests L R C e).xy i j) = (C j).card := by
    exact (numAsCard (fun i => i ∉ L j)).trans (col j)
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  · exact fun i => (rx i).trans (encodedCard e (rsub i)).symm
  · exact fun i h => (rhi i h).trans_eq (rx i).symm
  · intro i h
    exact (rx i).trans (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h))
  · exact fun j => (cx j).trans (encodedCard e (csub j)).symm
  · exact fun j _ => (chi j).trans_eq (cx j).symm
  · exact fun _ h => (h trivial).elim
  · intro x
    exact (numAsCard (fun i => (e x:E) ∈ R i)).trans
      ((same (e x)).trans (numAsCard (fun j => (e x:E) ∈ C j)).symm)
  · intro x _
    exact (bhi (e x) (e x).property).trans_eq (numAsCard (fun i => (e x:E) ∈ R i)).symm
  · exact fun _ h => (h trivial).elim

/-- Read the triangle cover, preserving every previously filled cell. -/
theorem fillVacancies (O : Fin n → Fin n → E) (e : Fin H.card ≃ ↥H)
    (rsub : ∀ i, R i ⊆ H) (csub : ∀ j, C j ⊆ H)
    (cover : Decomposes (requests L R C e)) :
    ∃ G, Keeps L O G ∧ (∀ i, (vacantRow L i).image (fun j => G j i) = R i) ∧
      ∀ j, (vacantCol L j).image (G j) = C j := by
  obtain ⟨T,ok⟩ := cover
  have xy (i j : Fin n) : num (T i j) = bit (i ∉ L j) := ok.xy i j
  have need (i j : Fin n) : i ∉ L j ↔ ∃ x, T i j x := by
    rw [← num_pos,xy]
    by_cases h : i ∈ L j <;> simp [h]
  have want (i : Fin n) (x : Fin H.card) : (e x : E) ∈ R i ↔ ∃ j, T i j x := by
    rw [← num_pos,ok.xz]
    by_cases h : (e x : E) ∈ R i <;> simp [requests,h]
  have give (j : Fin n) (x : Fin H.card) : (e x : E) ∈ C j ↔ ∃ i, T i j x := by
    rw [← num_pos,ok.yz]
    by_cases h : (e x : E) ∈ C j <;> simp [requests,h]
  have cell (j i : Fin n) : ∃ y : E, (i ∈ L j → y = O j i) ∧
      (i ∉ L j → ∃ x, T i j x ∧ (e x : E) = y) := by
    by_cases h : i ∈ L j
    · exact ⟨O j i,fun _ => rfl,fun hn => (hn h).elim⟩
    obtain ⟨x,hx⟩ := (need i j).mp h
    exact ⟨e x,fun hi => (h hi).elim,fun _ => ⟨x,hx,rfl⟩⟩
  choose G keep place using cell
  have read (i j : Fin n) (x : Fin H.card) (h : T i j x) :
      i ∉ L j ∧ G j i = (e x : E) := by
    have free := (need i j).mpr ⟨x,h⟩
    obtain ⟨y,hy,hg⟩ := place j i free
    have one := num_uniq (show num (T i j) = 1 by rw [xy]; simp [free])
    exact ⟨free,hg.symm.trans (congrArg (fun z => (e z : E)) (one.unique hy h))⟩
  refine ⟨G,fun j i hi => keep j i hi,?_,?_⟩
  · intro i
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      obtain ⟨x,hx,h⟩ := place j i (mem_filter.mp hj).2
      rw [← h]
      exact (want i x).mpr ⟨j,hx⟩
    · intro hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,rsub i hy⟩
      have eq : (e x : E) = y := congrArg Subtype.val hx
      obtain ⟨j,hj⟩ := (want i x).mp (eq.symm ▸ hy)
      obtain ⟨free,hg⟩ := read i j x hj
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,free⟩,hg.trans eq⟩
  · intro j
    ext y
    constructor
    · intro hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      obtain ⟨x,hx,h⟩ := place j i (mem_filter.mp hi).2
      rw [← h]
      exact (give j x).mpr ⟨i,hx⟩
    · intro hy
      obtain ⟨x,hx⟩ := e.surjective ⟨y,csub j hy⟩
      have eq : (e x : E) = y := congrArg Subtype.val hx
      obtain ⟨i,hi⟩ := (give j x).mp (eq.symm ▸ hy)
      obtain ⟨free,hg⟩ := read i j x hi
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,free⟩,hg.trans eq⟩

end RotaHighGirth.Growing
