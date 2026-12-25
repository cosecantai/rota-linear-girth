module
public import RotaHighGirth.LossTests

/-! Track the actual free cells and their assigned occurrences. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

variable {a : ℝ} {D : Fin n → Finset E} {K : Set E} {i : Fin n} {b : ℕ}
  {O : Fin n → Fin n → E}

def Filled (B P : Fin n → Finset E) (O : Fin n → Fin n → E) :=
  ∀ i, Set.InjOn (fun j => O j i) ↑(columns B P i) ∧
    (columns B P i).image (fun j => O j i) = available B P i

def cells (B P : Fin n → Finset E) (q : Finset (Fin n)) :=
  univ.biUnion fun i => (q ∩ columns B P i).image (fun j => (i,j))

def label (O : Fin n → Fin n → E) (p : Fin n × Fin n) := (p.1,O p.2 p.1)

def assigned (B P : Fin n → Finset E) (O : Fin n → Fin n → E) (q : Finset (Fin n)) :=
  (cells B P q).image (label O)

def shuffled (O : Fin n → Fin n → E) (σ : Actions D) (j : Fin n) := permute D (O j) σ

variable {q : Finset (Fin n)}

theorem memCells (p : Fin n × Fin n) :
    p ∈ cells B P q ↔ p.2 ∈ q ∩ columns B P p.1 := by
  obtain ⟨i,j⟩ := p
  simp [cells]

theorem Filled.labelInj (h : Filled B P O) (q) : Set.InjOn (label O) ↑(cells B P q) := by
  rintro ⟨i,j⟩ hx ⟨l,u⟩ hy eq
  have a : i = l := congrArg Prod.fst eq
  subst l
  have e : j = u := (h i).1 (mem_inter.mp ((memCells _).mp hx)).2
    (mem_inter.mp ((memCells _).mp hy)).2 (congrArg Prod.snd eq)
  rw [e]

theorem Filled.valid (h : Filled B P O) (q) : Valid (available B P) (assigned B P O q) := by
  intro p hp
  obtain ⟨⟨i,j⟩,hj,rfl⟩ := mem_image.mp hp
  change O j i ∈ available B P i
  rw [← (h i).2]
  exact mem_image.mpr ⟨j,(mem_inter.mp ((memCells _).mp hj)).2,rfl⟩

theorem Filled.slots (h : Filled B P O) (q) (i) :
    ((assigned B P O q).filter fun p => p.1 = i).card = (q ∩ columns B P i).card := by
  have eq : (assigned B P O q).filter (fun p => p.1 = i) =
      (q ∩ columns B P i).image (fun j => (i,O j i)) := by
    ext p
    constructor
    · intro hp
      obtain ⟨sub,eq⟩ := mem_filter.mp hp
      obtain ⟨⟨l,j⟩,hj,rfl⟩ := mem_image.mp sub
      change l = i at eq
      subst l
      exact mem_image.mpr ⟨j,(memCells (B:=B) (P:=P) (q:=q) (i,j)).mp hj,rfl⟩
    intro hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    exact mem_filter.mpr ⟨mem_image.mpr ⟨(i,j),(memCells (B:=B) (P:=P) (q:=q) (i,j)).mpr hj,rfl⟩,rfl⟩
  rw [eq,card_image_of_injOn]
  intro x hx y hy eq
  exact (h i).1 (mem_inter.mp hx).2 (mem_inter.mp hy).2 (congrArg Prod.snd eq)

theorem Filled.shuffle (h : Filled B P O) (σ : Actions (available B P)) :
    Filled B P (shuffled O σ) := by
  intro i
  have mem (j) (hj : j ∈ columns B P i) : O j i ∈ available B P i := by
    rw [← (h i).2]
    exact mem_image.mpr ⟨j,hj,rfl⟩
  have val (j) (hj : j ∈ columns B P i) :
      shuffled O σ j i = (σ i ⟨O j i,mem j hj⟩).val := by simp [shuffled,permute,mem j hj]
  constructor
  · intro j hj l hl eq
    change shuffled O σ j i = shuffled O σ l i at eq
    rw [val j hj,val l hl] at eq
    exact (h i).1 hj hl (congrArg Subtype.val ((σ i).injective (Subtype.ext eq)))
  ext x
  constructor
  · intro hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    rw [val j hj]
    exact Subtype.property _
  intro hx
  let y := (σ i).symm ⟨x,hx⟩
  have hy : y.val ∈ (columns B P i).image (fun j => O j i) :=
    (congrArg (fun A : Finset E => y.val ∈ A) (h i).2).mpr y.property
  obtain ⟨j,hj,eq⟩ := mem_image.mp hy
  have sub : (⟨O j i,mem j hj⟩ : available B P i) = y := Subtype.ext eq
  exact mem_image.mpr ⟨j,hj,by rw [val j hj,sub]; simp [y]⟩

theorem Filled.groupCount (h : Filled B P O) (σ : Actions (available B P)) (q) (K : Set E) :
    (omitted K σ (assigned B P O q)).card =
      ((cells B P q).filter fun p => shuffled O σ p.2 p.1 ∉ K).card := by
  let A := (cells B P q).filter fun p => shuffled O σ p.2 p.1 ∉ K
  have eq : omitted K σ (assigned B P O q) = A.image (label O) := by
    ext x
    constructor
    · intro hx
      obtain ⟨g,y⟩ := mem_filter.mp hx
      obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp g
      exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨ij,y⟩,rfl⟩
    intro hx
    obtain ⟨⟨i,j⟩,ij,rfl⟩ := mem_image.mp hx
    exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_filter.mp ij).1,(mem_filter.mp ij).2⟩
  rw [eq,card_image_of_injOn (h.labelInj q |>.mono (coe_subset.mpr (filter_subset _ _)))]

end RotaHighGirth.Growing.Loss
