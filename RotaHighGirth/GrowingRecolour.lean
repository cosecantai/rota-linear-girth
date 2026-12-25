module

public import RotaHighGirth.GrowingPalette
public import RotaHighGirth.GrowingShort

/-!
# Realizing groups of column requests

Each label has one position per provisional slot. Empty positions use
private dummy rows. The list theorem assigns actual colours to all
positions, so a colour forbidden at an empty position of a label must
appear at a real occurrence of that label.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset
open scoped Classical

private theorem restrictedSlots {T R E C : Type*} [Nonempty C]
    (A : Finset T) (l : T → R) (r : T → E) (s : T → ℕ) (L : T → Finset C)
    (proper : ∀ a ∈ A, ∀ b ∈ A, l a = l b ∨ r a = r b → s a = s b → a = b)
    (slot : ∀ a ∈ A, ∀ b ∈ A, l a = l b → s b < (L a).card) :
    ∃ f : T → C, (∀ a ∈ A, f a ∈ L a) ∧
      ∀ a ∈ A, ∀ b ∈ A, l a = l b ∨ r a = r b → f a = f b → a = b := by
  obtain ⟨g,ok,inj⟩ := Palette.bySlots
    (l := fun a : A => l a.val) (r := fun a : A => r a.val) (s := fun a : A => s a.val)
    (fun a b rel eq => Subtype.ext (proper a a.property b b.property rel eq))
    univ (fun a => L a.val) (fun a _ b _ => slot a a.property b b.property)
  let f (a : T) := if h : a ∈ A then g ⟨a,h⟩ else Classical.arbitrary C
  have eq (a : T) (ha : a ∈ A) : f a = g ⟨a,ha⟩ := dite_eq_left ha
  refine ⟨f,fun a ha => by rw [eq a ha]; exact ok _ (mem_univ _),?_⟩
  intro a ha b hb rel same
  rw [eq a ha,eq b hb] at same
  exact congrArg Subtype.val (inj ⟨a,ha⟩ (mem_univ _) ⟨b,hb⟩ (mem_univ _) rel same)

variable {E C K : Type*} [DecidableEq E] [DecidableEq C] [DecidableEq K]
variable {n : ℕ} {D : Finset C} {G : C → Fin n → E} {g : C → K} {s : C → ℕ}

/-- Columns asking for each label, irrespective of supplying row. -/
def requests (D : Finset C) (L : C → Finset (Fin n)) (O : C → Fin n → E) (e : E) :=
  D.filter fun j => e ∈ (L j).image (O j)

/-- The colours in the group of j. -/
def block (D : Finset C) (g : C → K) (j : C) := D.filter fun u => g u = g j

omit [DecidableEq C] in
theorem block_eq {j k : C} (eq : g j = g k) : block D g j = block D g k := by
  simp only [block,eq]

private noncomputable def source (G : C → Fin n → E) (g : C → K) (p : E × C) :
    (K × Fin n) ⊕ (E × C) :=
  if h : ∃ i, G p.2 i = p.1 then Sum.inl (g p.2,h.choose) else Sum.inr p

omit [DecidableEq C] [DecidableEq K] in
private theorem atRow {j : C} {i : Fin n} (inj : Function.Injective (G j)) :
    source G g (G j i,j) = Sum.inl (g j,i) := by
  have used : ∃ t, G j t = G j i := ⟨i,rfl⟩
  unfold source
  rw [dite_eq_left used,inj used.choose_spec]

private theorem recolourAux (U : Finset E) (g : C → K) (s : C → ℕ)
    (req : E → Finset C)
    (slots : ∀ j ∈ D, s j < (block D g j).card)
    (unique : ∀ j ∈ D, ∀ k ∈ D, g j = g k → s j = s k → j = k)
    (tail : ∀ e ∈ U, ∀ j ∈ D, (¬∃ i, G j i = e) →
      s j + (req e ∩ block D g j).card < (block D g j).card)
    [Nonempty C] :
    ∃ f : E × C → C, (∀ x ∈ U, ∀ j ∈ D, f (x,j) ∈ block D g j) ∧
      (∀ x ∈ U, ∀ j ∈ D, f (x,j) ∈ req x → ∃ i, G j i = x) ∧
      ∀ p ∈ U ×ˢ D, ∀ q ∈ U ×ˢ D,
        source G g p = source G g q ∨ (g p.2,p.1) = (g q.2,q.1) →
        f p = f q → p = q := by
  let L (p : E × C) := if ∃ i, G p.2 i = p.1 then block D g p.2
    else block D g p.2 \ req p.1
  have same (p q : E × C) (eq : source G g p = source G g q) :
      p = q ∨ (g p.2 = g q.2 ∧ ∃ i, G p.2 i = p.1 ∧ G q.2 i = q.1) := by
    unfold source at eq
    split at eq <;> split at eq
    · rename_i hp hq
      obtain ⟨group,row⟩ := Prod.mk.inj (Sum.inl.inj eq)
      exact Or.inr ⟨group,hp.choose,hp.choose_spec,by rw [row]; exact hq.choose_spec⟩
    · contradiction
    · contradiction
    exact Or.inl (Sum.inr.inj eq)
  obtain ⟨f,ok,inj⟩ := restrictedSlots (U ×ˢ D) (source G g) (fun p => (g p.2,p.1))
    (fun p => s p.2) L (by
      intro p hp q hq rel rank
      have agree := unique _ (mem_product.mp hp).2 _ (mem_product.mp hq).2
      rcases rel with row|lab
      · rcases same _ _ row with eq|⟨group,i,a,b⟩
        · exact eq
        have col := agree group rank
        rw [col] at a
        exact Prod.ext (a.symm.trans b) col
      obtain ⟨group,e⟩ := Prod.mk.inj lab
      exact Prod.ext e (agree group rank)) (by
      intro p hp q hq rel
      have group : g q.2 = g p.2 := by
        rcases same _ _ rel with rfl|⟨eq,_⟩
        · rfl
        exact eq.symm
      change s q.2 < (L p).card
      unfold L
      split
      · rw [← block_eq group]
        exact slots _ (mem_product.mp hq).2
      rename_i missing
      have eq : p = q := (same p q rel).resolve_right fun h =>
        missing ⟨h.2.choose,h.2.choose_spec.1⟩
      subst q
      rw [card_sdiff]
      have := tail _ (mem_product.mp hp).1 _ (mem_product.mp hp).2 missing
      omega)
  refine ⟨f,?_,?_,inj⟩
  · intro x hx j hj
    have inside := ok (x,j) (mem_product.mpr ⟨hx,hj⟩)
    unfold L at inside
    split at inside
    · exact inside
    exact (mem_sdiff.mp inside).1
  intro x hx j hj wants
  by_contra miss
  have inside := ok (x,j) (mem_product.mpr ⟨hx,hj⟩)
  unfold L at inside
  rw [ite_eq_right miss] at inside
  exact (mem_sdiff.mp inside).2 wants

/-- Recolour a preliminary grid within each group. For each label, it
suffices to occupy as many final slots as there are requests in the group. -/
theorem recolour {B : Fin n → Finset E} (req : E → Finset C)
    (inj : ∀ j ∈ D, Function.Injective (G j))
    (rows : ∀ i, D.image (fun j => G j i) = B i)
    (slots : ∀ j ∈ D, s j < (block D g j).card)
    (unique : ∀ j ∈ D, ∀ k ∈ D, g j = g k → s j = s k → j = k)
    (active : ∀ e, ∀ j ∈ req e, e ∈ univ.biUnion B)
    (tail : ∀ e ∈ univ.biUnion B, ∀ j ∈ D, (¬∃ i, G j i = e) →
      s j + (req e ∩ block D g j).card < (block D g j).card) :
    ∃ H : C → Fin n → E, (∀ j ∈ D, Function.Injective (H j)) ∧
      (∀ i, D.image (fun j => H j i) = B i) ∧
      ∀ e, ∀ j ∈ D, j ∈ req e → ∃ i, H j i = e := by
  obtain empty|⟨j₀,h₀⟩ := D.eq_empty_or_nonempty
  · exact ⟨G,inj,rows,by simp [empty]⟩
  let : Nonempty C := ⟨j₀⟩
  let U := univ.biUnion B
  have mem (i) (j) (hj : j ∈ D) : G j i ∈ U := by
    apply mem_biUnion.mpr
    exact ⟨i,mem_univ _,by rw [← rows]; exact mem_image.mpr ⟨j,hj,rfl⟩⟩
  obtain ⟨f,inside,real,proper⟩ := recolourAux U g s req slots unique tail
  have colour {e x : E} {j k : C} (he : e ∈ U) (hj : j ∈ D)
      (hx : x ∈ U) (hk : k ∈ D) (eq : f (e,j) = f (x,k)) : g j = g k :=
    (mem_filter.mp (inside e he j hj)).2.symm.trans <|
      (congrArg g eq).trans (mem_filter.mp (inside x hx k hk)).2
  have lab (e) (he : e ∈ U) : Set.InjOn (fun j => f (e,j)) ↑D := by
    intro j hj k hk eq
    exact congrArg Prod.snd (proper (e,j) (mem_product.mpr ⟨he,hj⟩)
      (e,k) (mem_product.mpr ⟨he,hk⟩) (Or.inr (Prod.ext (colour he hj he hk eq) rfl)) eq)
  let send (i : Fin n) (j : C) := f (G j i,j)
  have row (i) : Set.InjOn (send i) ↑D := by
    intro j hj k hk eq
    have group := colour (mem i j hj) hj (mem i k hk) hk eq
    exact congrArg Prod.snd (proper (G j i,j) (mem_product.mpr ⟨mem i _ hj,hj⟩)
      (G k i,k) (mem_product.mpr ⟨mem i _ hk,hk⟩)
      (Or.inl (by rw [atRow (inj j hj),atRow (inj k hk),group])) eq)
  have surj (i) : Set.SurjOn (send i) ↑D ↑D :=
    surjOn_of_injOn_of_card_le _ (fun j hj =>
      (mem_filter.mp (inside _ (mem i j hj) j hj)).1) (row i) le_rfl
  let back (i : Fin n) (j : C) := if hj : j ∈ D then (surj i hj).choose else j
  have inv (i) (j) (hj : j ∈ D) : back i j ∈ D ∧ send i (back i j) = j := by
    rw [show back i j = _ from dite_eq_left hj]
    exact (surj i hj).choose_spec
  have left (i) (j) (hj : j ∈ D) : back i (send i j) = j := by
    obtain ⟨hm,eq⟩ := inv i _ (mem_filter.mp (inside _ (mem i j hj) j hj)).1
    exact row i hm hj eq
  let H (j : C) (i : Fin n) := G (back i j) i
  refine ⟨H,?_,?_,?_⟩
  · intro j hj i k eq
    obtain ⟨hi,ei⟩ := inv i j hj
    obtain ⟨hk,ek⟩ := inv k j hj
    change G (back i j) i = G (back k j) k at eq
    unfold send at ei ek
    rw [eq] at ei
    have same := lab _ (mem k _ hk) hi hk (ei.trans ek.symm)
    rw [same] at eq
    exact inj _ hk eq
  · intro i
    rw [← rows i]
    ext e
    constructor
    · intro he
      obtain ⟨j,hj,rfl⟩ := mem_image.mp he
      exact mem_image.mpr ⟨_,(inv i j hj).1,rfl⟩
    intro he
    obtain ⟨j,hj,rfl⟩ := mem_image.mp he
    exact mem_image.mpr ⟨send i j,(mem_filter.mp (inside _ (mem i _ hj) j hj)).1,
      by unfold H; rw [left i j hj]⟩
  intro e j hj hreq
  have he := active e j hreq
  have onto : Set.SurjOn (fun t => f (e,t)) ↑D ↑D :=
    surjOn_of_injOn_of_card_le _ (fun t ht => (mem_filter.mp (inside e he t ht)).1)
      (lab e he) le_rfl
  obtain ⟨t,ht,rfl⟩ := onto hj
  obtain ⟨i,eq⟩ := real e he t ht hreq
  refine ⟨i,?_⟩
  have same : f (e,t) = send i t := by unfold send; rw [eq]
  change G (back i (f (e,t))) i = e
  rw [same,left i t ht,eq]

end RotaHighGirth.Growing.Request
