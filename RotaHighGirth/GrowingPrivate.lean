module

public import RotaHighGirth.GrowingRequestAssign

/-!
# Private labels for completely marked occurrences

Tag each occurrence of a heavily requested label by its row. The tagged
label can then only be supplied by that row. The row sets remain simple
and the number of incidences outside every n labels cannot decrease.
After extension all the tagged cells are fixed, so forgetting the tags
preserves column injectivity.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset

variable {C E K : Type*} [DecidableEq C] [DecidableEq E] [DecidableEq K]
variable {n h b : ℕ} {D : Finset C} {B : Fin n → Finset E} {g : C → K}
variable {L : C → Finset (Fin n)} {O : C → Fin n → E}

/-- Private copies eliminate skips at rows. The group request cap only
applies to the labels outside H. -/
theorem extendPrivate [Fintype K] (marks : Marked B D L O)
    (width : D.card ≤ n) (near : n + Fintype.card K * b ≤ D.card+h)
    (size : ∀ i, (B i).card = D.card) (col : ∀ e, freq B e ≤ D.card)
    (spread : SpreadRows B (8*h+Fintype.card K*b))
    (sep : ∀ j ∈ D, ∀ l ∈ D, g j = g l → ∀ i ∈ L j, i ∈ L l → j = l)
    (load : ∀ j ∈ D, ∑ l ∈ block D g j, (L l).card ≤ h)
    (H : Finset E) (one : 1 ≤ b)
    (complete : ∀ e ∈ H, ∀ i, e ∈ B i → ∃ j ∈ D, i ∈ L j ∧ O j i = e)
    (cap : ∀ e ∉ H, ∀ j ∈ D, (requests D L O e ∩ block D g j).card ≤ b) :
    ∃ F : C → Fin n → E, (∀ j ∈ D, Function.Injective (F j)) ∧
      (∀ i, D.image (fun j => F j i) = B i) ∧
      ∀ e, ∀ j ∈ D, j ∈ requests D L O e → ∃ i, F j i = e := by
  let tag (i : Fin n) (e : E) : E × Option (Fin n) :=
    (e,if e ∈ H then some i else none)
  let R (i : Fin n) := (B i).image (tag i)
  let T (j : C) (i : Fin n) := tag i (O j i)
  have ti (i : Fin n) : Function.Injective (tag i) := fun _ _ eq => congrArg Prod.fst eq
  have fixed {i l : Fin n} {x e : E} (he : e ∈ H) (eq : tag i x = tag l e) : i = l := by
    have same : x = e := congrArg Prod.fst eq
    subst x
    simpa [tag,he] using eq
  have ok : Marked R D L T := by
    refine ⟨fun j hj i hi => mem_image_of_mem _ (marks.holds _ hj i hi),?_,?_⟩
    · intro j hj i hi l hl eq
      exact marks.inj _ hj hi hl (congrArg Prod.fst eq)
    intro j hj l hl i hi il eq
    exact marks.rowInj _ hj _ hl i hi il (ti i eq)
  have row (i : Fin n) : (R i).card = D.card :=
    (card_image_of_injective _ (ti i)).trans (size i)
  have freq' (p : E × Option (Fin n)) : freq R p ≤ D.card := by
    apply le_trans _ (col p.1)
    apply card_le_card
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,hx⟩
  have wide : SpreadRows R (8*h+Fintype.card K*b) := by
    intro U sm
    refine (spread (U.image Prod.fst) (card_image_le.trans sm)).trans (sum_le_sum ?_)
    intro i _
    apply card_le_card_of_injOn (tag i) _ (ti i).injOn
    intro e he
    obtain ⟨mem,out⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨mem_image_of_mem _ mem,fun h => out (mem_image_of_mem Prod.fst h)⟩
  have maxReq (p : E × Option (Fin n)) (j) (hj : j ∈ D) :
      (requests D L T p ∩ block D g j).card ≤ b := by
    by_cases high : p.1 ∈ H
    · refine (card_le_card inter_subset_left).trans ((ok.card_le p).trans (le_trans ?_ one))
      apply card_le_one.mpr
      intro i hi l hl
      obtain ⟨x,_,xi⟩ := mem_image.mp (mem_filter.mp hi).2
      obtain ⟨y,_,yl⟩ := mem_image.mp (mem_filter.mp hl).2
      have hy : y = p.1 := congrArg Prod.fst yl
      exact fixed (hy.symm ▸ high) (xi.trans yl.symm)
    have sub : requests D L T p ⊆ requests D L O p.1 := by
      intro l hl
      obtain ⟨ld,m⟩ := mem_filter.mp hl
      obtain ⟨i,hi,eq⟩ := mem_image.mp m
      exact mem_filter.mpr ⟨ld,mem_image.mpr ⟨i,hi,congrArg Prod.fst eq⟩⟩
    exact (card_le_card (inter_subset_inter sub (Subset.refl _))).trans (cap _ high j hj)
  obtain ⟨G,inj,rows,serve⟩ := extendGrouped ok width near row freq' wide sep load maxReq
  let F (j : C) (i : Fin n) := (G j i).1
  have output (i) : D.image (fun j => F j i) = B i := by
    change D.image (Prod.fst ∘ fun j => G j i) = B i
    rw [image_comp,rows]
    simp [R,← image_comp,Function.comp_def,tag]
  have loc (j) (hj : j ∈ D) (i) : F j i ∈ B i ∧ G j i = tag i (F j i) := by
    have r : G j i ∈ R i := by rw [← rows]; exact mem_image_of_mem (fun j => G j i) hj
    obtain ⟨e,he,eq⟩ := mem_image.mp r
    have same : e = F j i := congrArg Prod.fst eq
    rw [← same]
    exact ⟨he,eq.symm⟩
  have lock (j) (hj : j ∈ D) (i) (high : F j i ∈ H) :
      i ∈ L j ∧ O j i = F j i := by
    obtain ⟨l,hl,il,eq⟩ := complete _ high i (loc j hj i).1
    have want : l ∈ requests D L T (tag i (F j i)) :=
      mem_filter.mpr ⟨hl,mem_image.mpr ⟨i,il,congrArg (tag i) eq⟩⟩
    obtain ⟨a,ha⟩ := serve _ _ hl want
    have same := fixed high ((loc _ hl a).2.symm.trans ha)
    subst a
    have unique : Set.InjOn (fun l => F l i) ↑D :=
      card_image_iff.mp (by rw [output,size])
    have hit : l = j := unique hl hj (congrArg Prod.fst (ha.trans (loc j hj i).2.symm))
    subst l
    exact ⟨il,eq⟩
  refine ⟨F,?_,output,?_⟩
  · intro j hj i l eq
    by_cases high : F j l ∈ H
    · obtain ⟨il,el⟩ := lock j hj l high
      obtain ⟨ii,ei⟩ := lock j hj i (eq.symm ▸ high)
      exact marks.inj _ hj ii il (ei.trans (eq.trans el.symm))
    apply inj j hj
    rw [(loc j hj i).2,(loc j hj l).2,eq]
    simp [tag,high]
  intro e j hj req
  obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_filter.mp req).2
  obtain ⟨l,eq⟩ := serve (T j i) j hj (mem_filter.mpr ⟨hj,mem_image_of_mem _ hi⟩)
  exact ⟨l,congrArg Prod.fst eq⟩

end RotaHighGirth.Growing.Request
