module
public import RotaHighGirth.ELightPaths

/-! A path exchanges one copy of each endpoint. Its end label is
absent from the first column whenever single in the second column. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}
variable {A C : Fin n → E} {y : E} {F K t r j U P Q S : Fin n} {a : ℕ}

def copies (A : Fin n → E) (x : E) := (univ.filter fun i => A i = x).card

def unit (x y : E) : ℕ := if x = y then 1 else 0

theorem copies_pos (A : Fin n → E) (x : E) :
    0 < copies A x ↔ x ∈ labels A := by
  simp [copies,card_pos,Finset.Nonempty,labels]

theorem copies_le (A : Fin n → E) (x : E) :
    copies A x ≤ 1 ↔ ∀ i j, A i = x → A j = x → i = j := by
  simp only [copies,card_le_one,mem_filter,mem_univ,true_and]
  exact ⟨fun h i j hi hj => h i hi j hj,fun h i hi j hj => h i j hi hj⟩

theorem tag_single (m : copies A (A i) ≤ 1) : tag A i = (A i,none) := by
  have p : ∀ j, A j = A i → i ≤ j :=
    fun j e => ((copies_le ..).mp m i j rfl e).le
  simp only [tag,ite_eq_left p]

theorem endpoint_mem (m : x ∈ labels A \ labels C) : (endpoint A C x).1 ∈ labels C := by
  obtain ⟨i,_,e⟩ := mem_image.mp (mem_sdiff.mp (trail_path m).symm.mem).1
  exact mem_image.mpr ⟨i,mem_univ _,congrArg Prod.fst e⟩

theorem endpoint_single (m : x ∈ labels A \ labels C)
    (one : copies C (endpoint A C x).1 ≤ 1) :
    endpoint A C x = ((endpoint A C x).1,none) := by
  obtain ⟨i,_,e⟩ := mem_image.mp (mem_sdiff.mp (trail_path m).symm.mem).1
  rw [← e] at one ⊢
  exact tag_single one

theorem endpoint_fresh (m : x ∈ labels A \ labels C)
    (one : copies C (endpoint A C x).1 ≤ 1) :
    (endpoint A C x).1 ∉ labels A := by
  intro bad
  exact (trail_path m).right ((endpoint_single m one).symm ▸ (tag_none _ _).mpr bad)

theorem endpoint_inj (inj : Function.Injective C) :
    Set.InjOn (fun x => (endpoint A C x).1) (↑(labels A \ labels C) : Set E) := by
  intro x hx y hy eq
  have one z : copies C z ≤ 1 := (copies_le ..).mpr fun i j u v => inj (u.trans v.symm)
  have same := (endpoint_single hx (one _)).trans ((congrArg (fun z => (z,none)) eq).trans
    (endpoint_single hy (one _)).symm)
  exact (Prod.mk.inj ((paths (tag_injective A) (tag_injective C)).choose_spec.choose_spec.2.1
    (tag_mem hx) (tag_mem hy) same)).1

def Balance (A C : Fin n → E) (x y : E) :=
  ∀ z, copies C z + unit x z = copies A z + unit y z

theorem path_balance {T : Finset (Fin n)} {a b : E × Option (Fin n)}
    (p : Path (tag A) (tag C) T a b) :
    Balance A (switch (↑T : Set (Fin n)) A C) a.1 b.1 := by
  intro z
  let f (u : E × Option (Fin n)) := unit u.1 z
  let D := switch (↑T : Set (Fin n)) (tag A) (tag C)
  have convert (V : Fin n → E) (W : Fin n → E × Option (Fin n)) (inj : Function.Injective W)
      (e : ∀ i, (W i).1 = V i) : copies V z = ∑ v ∈ labels W, f v := by
    unfold labels
    rw [sum_image inj.injOn,copies,card_filter]
    simp only [f,unit,e]
  rw [convert _ D (p.injective (tag_injective A)) (by
    intro i; simp [D,switch,tag]; split <;> rfl),convert A (tag A) (tag_injective A) (fun _ => rfl)]
  have m := (mem_sdiff.mp p.mem).1
  have no : b ∉ (labels (tag A)).erase a := fun k => p.right (mem_erase.mp k).2
  unfold D
  rw [p.switched (tag_injective A),sum_insert no,← add_sum_erase (labels (tag A)) f m]
  change f b + _ + f a = f a + _ + f b
  omega

theorem ProperInstalled (pg : Proper B G) (bases : ∀ i, (B i).card = n)
    (lock : Keeps L O G) : Installed B G O L h := by
  refine ⟨pg.rows,lock,?_,?_⟩
  · intro j Q _
    exact (card_le_card_of_injOn (G j) (fun _ m => (mem_filter.mp m).2)
      (pg.injective j).injOn).trans (Nat.le_add_right _ _)
  intro x hot
  rw [pg.frequency bases]
  unfold light at hot
  omega

end RotaHighGirth.Growing.ESpread
