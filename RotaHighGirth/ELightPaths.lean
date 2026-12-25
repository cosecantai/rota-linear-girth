module
public import RotaHighGirth.EInstallHeavy
public import RotaHighGirth.Paths

/-! Alternating paths when light labels may still repeat. Give one
occurrence of each label the common tag and mark all further copies by
their rows. The ordinary alternating paths on tagged labels are disjoint. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}
variable {A C : Fin n → E} {y : E}

def tag (A : Fin n → E) (i : Fin n) : E × Option (Fin n) :=
  (A i, if ∀ j, A j = A i → i ≤ j then none else some i)

theorem tag_injective (A : Fin n → E) : Function.Injective (tag A) := by
  intro i j m
  obtain ⟨a,c⟩ := Prod.mk.inj m
  split_ifs at c with u v
  · exact le_antisymm (u j a.symm) (v i a)
  exact Option.some.inj c

theorem tag_none (A : Fin n → E) (x : E) : (x,none) ∈ labels (tag A) ↔ x ∈ labels A := by
  constructor
  · rintro m
    obtain ⟨i,hi,e⟩ := mem_image.mp m
    exact mem_image.mpr ⟨i,hi,congrArg Prod.fst e⟩
  intro m
  let S := univ.filter fun i => A i = x
  obtain ⟨r,hr,e⟩ := mem_image.mp m
  have nz : S.Nonempty := ⟨r,mem_filter.mpr ⟨hr,e⟩⟩
  have t := (mem_filter.mp (min'_mem S nz)).2
  have p : ∀ j, A j = A (S.min' nz) → S.min' nz ≤ j := fun j u =>
    min'_le S _ (mem_filter.mpr ⟨mem_univ _,u.trans t⟩)
  exact mem_image.mpr ⟨_,mem_univ _,by unfold tag; rw [ite_eq_left p,t]⟩

def endpoint (A C : Fin n → E) (x : E) :=
  (paths (tag_injective A) (tag_injective C)).choose (x,none)

def trail (A C : Fin n → E) (x : E) :=
  (paths (tag_injective A) (tag_injective C)).choose_spec.choose (x,none)

def Test (G : Grid n E) (L : Fin n → Finset (Fin n)) (a : ℕ)
    (C U : Fin n) (x : E) (avoid : Finset (Fin n)) : Prop :=
  x ∉ cols G C ∨ (x ∉ cols G U ∧ (trail (G C) (G U) x).card ≤ a ∧
    Disjoint (trail (G C) (G U) x) (L C ∪ L U ∪ avoid))

theorem tag_mem (m : x ∈ labels A \ labels C) :
    (x,none) ∈ labels (tag A) \ labels (tag C) := by
  simpa only [mem_sdiff,tag_none] using m

theorem trail_path (m : x ∈ labels A \ labels C) :
    Path (tag A) (tag C) (trail A C x) (x,none) (endpoint A C x) :=
  (paths (tag_injective A) (tag_injective C)).choose_spec.choose_spec.1 _ (tag_mem m)

theorem trail_disjoint (A C : Fin n → E) :
    (↑(labels A \ labels C) : Set E).PairwiseDisjoint (trail A C) := by
  intro x hx y hy ne
  exact (paths (tag_injective A) (tag_injective C)).choose_spec.choose_spec.2.2
    (tag_mem hx) (tag_mem hy) (fun m => ne (Prod.mk.inj m).1)

end RotaHighGirth.Growing.ESpread
