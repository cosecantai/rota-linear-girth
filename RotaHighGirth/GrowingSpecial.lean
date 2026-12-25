module

public import RotaHighGirth.GrowingInstall

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

variable {i : Fin n} {f : E → Fin n} {U : Finset E} {s : ℕ}

/-- Reassign exactly the slots belonging to U. Legality of the new
permutation is the only condition on the replacement. -/
theorem RowPlan.reassign (h : RowPlan R S L i f) (sub : U ⊆ R i)
    (e π : Fin s ≃ ↥U)
    (ok : ∀ u, (π u : E) ∉ S (f (e u))) :
    ∃ g, RowPlan R S L i g ∧ ∀ u, g (π u) = f (e u) := by
  let σ := π.symm.trans e
  let p (x : E) : E := if hx : x ∈ U then (σ ⟨x,hx⟩ : E) else x
  have eq (u : Fin s) : p (π u) = (e u : E) := by
    unfold p
    rw [dite_eq_left (π u).property]
    simp [σ]
  have mem (x : E) (hx : x ∈ R i) : p x ∈ R i := by
    unfold p
    split
    · exact sub (Subtype.property _)
    exact hx
  have range : (R i).image p = R i := by
    apply Subset.antisymm (image_subset_iff.mpr mem)
    intro x hx
    by_cases hu : x ∈ U
    · obtain ⟨u,hit⟩ := e.surjective ⟨x,hu⟩
      exact mem_image.mpr ⟨π u,sub (π u).property,
        (eq u).trans (congrArg Subtype.val hit)⟩
    exact mem_image.mpr ⟨x,hx,dite_eq_right hu⟩
  have one : Set.InjOn p ↑(R i) := card_image_iff.mp (by rw [range])
  refine ⟨f ∘ p,⟨h.inj.comp one mem,?_,?_⟩,fun u => congrArg f (eq u)⟩
  · rw [← image_image,range,h.cover]
  intro x hx
  by_cases hu : x ∈ U
  · obtain ⟨u,hit⟩ := π.surjective ⟨x,hu⟩
    have back : (π u : E) = x := congrArg Subtype.val hit
    rw [← back,Function.comp_apply,eq]
    exact ok u
  rw [Function.comp_apply,show p x = x from dite_eq_right hu]
  exact h.fresh _ hx

/-- An exceptional row can be matched and then permuted on the
specified labels before any of the other exceptional rows are filled. -/
theorem PartialRows.special (h : PartialRows B R S O L) (i : Fin n)
    {a b q k c : ℕ} {G : Finset E} (V : Fin n → Finset E)
    (col : ∀ j, (S j).card ≤ a) (few : ∀ x ∈ R i, freq S x ≤ b)
    (room : a+b ≤ (R i).card) (sub : U ⊆ R i)
    (rare : ∀ x ∈ U, freq S x ≤ c) (many : 100*q*(2*k)+c+a ≤ U.card)
    (span : ∀ j, M.Spanning ((G : Set E) ∪ ↑(S j ∪ V j)))
    (choose : ∀ (A : Fin U.card → Set E) (P : Fin U.card → Finset E),
      (∀ u, (P u : Set E) ⊆ A u) →
      (∀ w ∈ U, (univ.filter fun u => w ∈ P u).card ≤ c) →
      (∀ u, 100*q*(2*k)+c ≤ (U \ P u).card) →
      (∀ u, M.Spanning ((G : Set E) ∪ A u)) →
      ∃ π : Fin U.card ≃ ↥U, legal P π ∧ ∀ Z ⊆ G, Z.card ≤ 2*k →
        q*Z.card ≤ (scored (success M G Z U A) π).card) :
    ∃ L' O' S', PartialRows B (fun u => if u = i then ∅ else R u) S' O' L' ∧
      (∀ j, S j ⊆ S' j) ∧ (∀ j, (S' j).card ≤ (S j).card + 1) ∧
      ∃ (slots : Fin U.card → Fin n) (π : Fin U.card ≃ ↥U), Function.Injective slots ∧
        (∀ u, (π u : E) ∈ S' (slots u)) ∧
        ∀ Z ⊆ G, Z.card ≤ 2*k →
          q*Z.card ≤ (scored (success M G Z U (fun u => ↑(S (slots u) ∪ V (slots u)))) π).card := by
  obtain ⟨f,p⟩ := h.plan i col few room
  let e := (Fintype.equivFinOfCardEq (α := ↥U) (Fintype.card_coe U)).symm
  let slots (u : Fin U.card) := f (e u)
  have inj : Function.Injective slots :=
    fun x y eq => e.injective (Subtype.ext (p.inj (sub (e x).property) (sub (e y).property) eq))
  have blocked (x : E) (hx : x ∈ U) :
      (univ.filter fun u => x ∈ S (slots u)).card ≤ c := by
    apply le_trans _ (rare x hx)
    apply card_le_card_of_injOn slots
    · intro u hu
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hu).2⟩
    exact inj.injOn
  have avail (u : Fin U.card) : 100*q*(2*k)+c ≤ (U \ S (slots u)).card := by
    have le : U.card ≤ (U \ S (slots u)).card + (S (slots u)).card :=
      card_le_card_sdiff_add_card
    have := col (slots u)
    omega
  obtain ⟨π,ok,wins⟩ := choose (fun u => ↑(S (slots u) ∪ V (slots u))) (fun u => S (slots u))
    (fun _ => coe_subset.mpr subset_union_left) blocked avail (fun u => span (slots u))
  obtain ⟨g,new,atSlot⟩ := p.reassign sub e π ok
  obtain ⟨L',O',S',done,_,_,more,size,held⟩ := h.install new
  refine ⟨_,_,_,done,more,size,slots,π,inj,?_,wins⟩
  intro u
  have mem := held _ (sub (π u).property)
  rw [atSlot] at mem
  exact mem

end RotaHighGirth.Growing
