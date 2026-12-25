module

public import RotaHighGirth.GrowingIntermediate

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

variable {i : Fin n} {a b : ℕ}

/-- A bijection from the remaining entries of a row to its vacancies. -/
structure RowPlan (R S : Fin n → Finset E) (L : Fin n → Finset (Fin n)) (i : Fin n)
    (f : E → Fin n) : Prop where
  inj : Set.InjOn f (R i)
  cover : (R i).image f = vacantRow L i
  fresh : ∀ x ∈ R i, x ∉ S (f x)

theorem PartialRows.plan (h : PartialRows B R S O L) (i : Fin n)
    (col : ∀ j, (S j).card ≤ a) (few : ∀ e ∈ R i, freq S e ≤ b)
    (room : a+b ≤ (R i).card) : ∃ f, RowPlan R S L i f := by
  have low (e : E) (he : e ∈ R i) :
      ((vacantRow L i).filter fun j => e ∈ S j).card ≤ b :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (few e he)
  obtain ⟨f,inj,cover,free⟩ := avoidSparse (R i) (vacantRow L i) S
    (Fin.pos i) (h.rowCount i).symm room (fun j _ => col j) low
  exact ⟨f,inj,cover,free⟩

theorem PartialRows.install (h : PartialRows B R S O L) {f : E → Fin n}
    (p : RowPlan R S L i f) :
    ∃ L' O' S', PartialRows B (fun u => if u = i then ∅ else R u) S' O' L' ∧
      (∀ j, L j ⊆ L' j) ∧ Keeps L O O' ∧
      (∀ j, S j ⊆ S' j) ∧ (∀ j, (S' j).card ≤ (S j).card + 1) ∧
      ∀ x ∈ R i, x ∈ S' (f x) := by
  obtain ⟨x,_⟩ := card_pos.mp (show 0 < (B i).card by rw [h.bases]; exact Fin.pos i)
  let : Nonempty E := ⟨x⟩
  let g := Function.invFunOn f (R i : Set E)
  let J (j : Fin n) := if i ∈ L j then ∅ else ({i} : Finset (Fin n))
  let P (j _ : Fin n) := g j
  have key (j u : Fin n) : u ∈ J j ↔ u = i ∧ j ∈ vacantRow L i := by
    by_cases hj : i ∈ L j <;> simp [J,hj,vacantRow]
  have hit (e : E) (he : e ∈ R i) : g (f e) = e := p.inj.leftInvOn_invFunOn he
  have good (j : Fin n) (hj : j ∈ vacantRow L i) : g j ∈ R i ∧ f (g j) = j := by
    rw [← p.cover] at hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hj
    rw [hit e he]
    exact ⟨he,rfl⟩
  have consume (u : Fin n) : (taken J u).image (fun j => P j u) =
      if u = i then R i else ∅ := by
    by_cases hu : u = i
    · subst u
      rw [ite_eq_left rfl]
      ext e
      constructor
      · intro he
        obtain ⟨j,hj,rfl⟩ := mem_image.mp he
        exact (good j ((key j i).mp (mem_taken.mp hj)).2).1
      intro he
      have hi : f e ∈ vacantRow L i := p.cover ▸ mem_image_of_mem _ he
      exact mem_image.mpr ⟨f e,mem_taken.mpr ((key _ _).mpr ⟨rfl,hi⟩),hit _ he⟩
    have eq : taken J u = ∅ := eq_empty_iff_forall_notMem.mpr fun j hj =>
      hu ((key j u).mp (mem_taken.mp hj)).1
    simp [hu,eq]
  have free (j : Fin n) : Disjoint (L j) (J j) := by
    by_cases hj : i ∈ L j <;> simp [J,hj]
  have supply (u : Fin n) : (taken J u).image (fun j => P j u) ⊆ R u := by
    rw [consume]
    split
    next eq => rw [eq]
    simp
  have inj (u : Fin n) : Set.InjOn (fun j => P j u) ↑(taken J u) := by
    intro j hj l hl eq
    have a := (good j ((key j u).mp (mem_taken.mp hj)).2).2
    have b := (good l ((key l u).mp (mem_taken.mp hl)).2).2
    exact a.symm.trans ((congrArg f eq).trans b)
  have apart (j : Fin n) : Disjoint (S j) ((J j).image (P j)) := by
    apply disjoint_left.mpr
    intro e mem he
    obtain ⟨u,hu,rfl⟩ := mem_image.mp he
    obtain ⟨a,b⟩ := good j ((key _ _).mp hu).2
    have no := p.fresh _ a
    rw [b] at no
    exact no mem
  have one (j : Fin n) : (J j).card ≤ 1 := by unfold J; split <;> simp
  obtain ⟨O',done,keep⟩ := h.extend free supply inj apart
    (fun j _ ha _ hb _ => card_le_one.mp (one j) _ ha _ hb)
  have rest : (fun u => R u \ (taken J u).image (fun j => P j u)) =
      (fun u => if u = i then ∅ else R u) := by
    funext u
    rw [consume]
    by_cases hu : u = i <;> simp [hu]
  rw [rest] at done
  refine ⟨_,_,_,done,fun j => subset_union_left,keep,fun j => subset_union_left,
    fun j => (card_union_le ..).trans (Nat.add_le_add_left (card_image_le.trans (one j)) _),?_⟩
  intro e he
  have mem : f e ∈ vacantRow L i := by rw [← p.cover]; exact mem_image_of_mem _ he
  exact mem_union_right _ (mem_image.mpr ⟨i,(key _ _).mpr ⟨rfl,mem⟩,hit _ he⟩)

end RotaHighGirth.Growing
