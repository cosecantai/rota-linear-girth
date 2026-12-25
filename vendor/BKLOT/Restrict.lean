/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.AbsTriImage
public import BKLOT.Lemma74

/-!
# Restricting edge sets to a part and lifting them back

The assembly of §11 applies Lemma 11.1 inside every part `S` of a partition, viewed as the
subtype `↥S`. Edge sets of `W` inside `S` are pulled back to `↥S` (`restr`) and edge sets of `↥S`
are pushed forward along the inclusion (`lift`); triangle decompositions and degrees are
transported.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W] (S : Finset W)

/-- The edges of `E` inside `S`, as edges of the subtype `↥S`. -/
def restr (E : Finset (Sym2 W)) : Finset (Sym2 S) := univ.filter fun e => e.map Subtype.val ∈ E

/-- The image of an edge set of `↥S` in `W`. -/
def lift (F : Finset (Sym2 S)) : Finset (Sym2 W) := F.image (Sym2.map Subtype.val)

/-- The vertices of `T ⊆ ↥S` in `W`. -/
def liftV (T : Finset S) : Finset W := T.map (Function.Embedding.subtype _)

variable {S}

theorem sym2_map_val_injective : Function.Injective (Sym2.map (Subtype.val : S → W)) :=
  Sym2.map.injective Subtype.val_injective

@[simp] theorem mem_restr {E : Finset (Sym2 W)} {x y : S} : s(x, y) ∈ restr S E ↔ s(x.1, y.1) ∈ E := by
  simp [restr]

theorem mem_restr' {E : Finset (Sym2 W)} {e : Sym2 S} : e ∈ restr S E ↔ e.map Subtype.val ∈ E := by
  simp [restr]

@[simp] theorem mem_lift_mk {F : Finset (Sym2 S)} {x y : S} : s(x.1, y.1) ∈ lift S F ↔ s(x, y) ∈ F := by
  unfold lift
  rw [show s(x.1, y.1) = Sym2.map Subtype.val s(x, y) from rfl,
    (sym2_map_val_injective).mem_finset_image]

@[simp] theorem mem_liftV {T : Finset S} {x : W} : x ∈ liftV S T ↔ ∃ h : x ∈ S, ⟨x, h⟩ ∈ T := by
  unfold liftV
  simp only [mem_map, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩
  · rintro ⟨h, hx⟩; exact ⟨⟨x, h⟩, hx, rfl⟩

theorem mem_liftV_val {T : Finset S} {x : S} : x.1 ∈ liftV S T ↔ x ∈ T := by
  rw [mem_liftV]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨x.2, h⟩⟩

theorem card_liftV (T : Finset S) : #(liftV S T) = #T := card_map _

theorem liftV_subset (T : Finset S) : liftV S T ⊆ S := fun x hx => (mem_liftV.1 hx).1

theorem mem_lift {F : Finset (Sym2 S)} {e : Sym2 W} :
    e ∈ lift S F ↔ ∃ f ∈ F, f.map Subtype.val = e := mem_image

theorem lift_vertex {F : Finset (Sym2 S)} {e : Sym2 W} (he : e ∈ lift S F) : ∀ v ∈ e, v ∈ S := by
  obtain ⟨f, -, rfl⟩ := mem_lift.1 he
  intro v hv
  obtain ⟨w, -, rfl⟩ := Sym2.mem_map.1 hv
  exact w.2

theorem lift_mono {F F' : Finset (Sym2 S)} (h : F ⊆ F') : lift S F ⊆ lift S F' := image_subset_image h

theorem lift_union (F F' : Finset (Sym2 S)) : lift S (F ∪ F') = lift S F ∪ lift S F' := image_union _ _

theorem lift_sdiff (F F' : Finset (Sym2 S)) : lift S (F \ F') = lift S F \ lift S F' := by
  ext e
  simp only [lift, mem_image, mem_sdiff]
  constructor
  · rintro ⟨f, ⟨hf, hf'⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, fun ⟨g, hg, hge⟩ => hf' (sym2_map_val_injective hge ▸ hg)⟩
  · rintro ⟨⟨f, hf, rfl⟩, hn⟩
    exact ⟨f, ⟨hf, fun hf' => hn ⟨f, hf', rfl⟩⟩, rfl⟩

theorem lift_inter (F F' : Finset (Sym2 S)) : lift S (F ∩ F') = lift S F ∩ lift S F' := by
  ext e
  simp only [lift, mem_image, mem_inter]
  constructor
  · rintro ⟨f, ⟨hf, hf'⟩, rfl⟩; exact ⟨⟨f, hf, rfl⟩, ⟨f, hf', rfl⟩⟩
  · rintro ⟨⟨f, hf, rfl⟩, ⟨g, hg, hge⟩⟩
    exact ⟨f, ⟨hf, sym2_map_val_injective hge ▸ hg⟩, rfl⟩

theorem disjoint_lift {F F' : Finset (Sym2 S)} (h : Disjoint F F') : Disjoint (lift S F) (lift S F') := by
  rw [disjoint_iff_inter_eq_empty, ← lift_inter, disjoint_iff_inter_eq_empty.1 h]
  rfl

theorem card_lift (F : Finset (Sym2 S)) : #(lift S F) = #F :=
  card_image_of_injective _ sym2_map_val_injective

theorem lift_restr (E : Finset (Sym2 W)) : lift S (restr S E) = insideE S E := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := mem_lift.1 he
    exact mem_filter.2 ⟨mem_restr'.1 hf, lift_vertex he⟩
  · intro he
    obtain ⟨heE, hin⟩ := mem_filter.1 he
    induction e using Sym2.ind with
    | _ x y =>
      have hx := hin x (Sym2.mem_mk_left _ _)
      have hy := hin y (Sym2.mem_mk_right _ _)
      exact (mem_lift_mk (x := ⟨x, hx⟩) (y := ⟨y, hy⟩)).2 (mem_restr.2 heE)

theorem restr_lift (F : Finset (Sym2 S)) : restr S (lift S F) = F := by
  ext e
  induction e using Sym2.ind with
  | _ x y => rw [mem_restr, mem_lift_mk]

theorem lift_subset_insideE {F : Finset (Sym2 S)} {E : Finset (Sym2 W)} (h : F ⊆ restr S E) :
    lift S F ⊆ insideE S E := lift_restr E ▸ lift_mono h

theorem restr_mono {E E' : Finset (Sym2 W)} (h : E ⊆ E') : restr S E ⊆ restr S E' :=
  fun _ he => mem_restr'.2 (h (mem_restr'.1 he))

theorem restr_sdiff (E E' : Finset (Sym2 W)) : restr S (E \ E') = restr S E \ restr S E' := by
  ext e; simp only [mem_restr', mem_sdiff]

theorem restr_union (E E' : Finset (Sym2 W)) : restr S (E ∪ E') = restr S E ∪ restr S E' := by
  ext e; simp only [mem_restr', mem_union]

/-- Triangle decompositions lift. -/
theorem HasTriDecomp.lift {F : Finset (Sym2 S)} (h : HasTriDecomp F) : HasTriDecomp (lift S F) :=
  h.image Subtype.val_injective.injOn

/-- Degrees lift. -/
theorem dg_lift (F : Finset (Sym2 S)) (x : S) (T : Finset S) :
    dg (lift S F) x.1 (liftV S T) = dg F x T := by
  unfold dg
  rw [← card_liftV (S := S) (nbIn F x T)]
  congr 1
  ext z
  simp only [mem_nbIn, mem_liftV]
  constructor
  · rintro ⟨⟨hz, hzT⟩, he⟩
    exact ⟨hz, hzT, (mem_lift_mk (x := x) (y := ⟨z, hz⟩)).1 he⟩
  · rintro ⟨hz, hzT, he⟩
    exact ⟨⟨hz, hzT⟩, (mem_lift_mk (x := x) (y := ⟨z, hz⟩)).2 he⟩

theorem dg_restr (E : Finset (Sym2 W)) (x : S) (T : Finset S) :
    dg (restr S E) x T = dg E x.1 (liftV S T) := by
  rw [← dg_lift, lift_restr]
  unfold dg
  congr 1
  ext z
  simp only [mem_nbIn, insideE, mem_filter]
  constructor
  · rintro ⟨hz, he, -⟩; exact ⟨hz, he⟩
  · rintro ⟨hz, he⟩
    refine ⟨hz, he, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    · exact x.2
    · exact liftV_subset T hz

theorem edeg_lift (F : Finset (Sym2 S)) (x : S) : edeg (lift S F) x.1 = edeg F x := by
  unfold edeg
  rw [← card_lift (S := S) (F.filter fun e => x ∈ e)]
  congr 1
  ext e
  simp only [mem_filter, lift, mem_image]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hx⟩
    obtain ⟨w, hw, hwx⟩ := Sym2.mem_map.1 hx
    exact ⟨f, ⟨hf, Subtype.val_injective hwx ▸ hw⟩, rfl⟩
  · rintro ⟨f, ⟨hf, hx⟩, rfl⟩
    exact ⟨⟨f, hf, rfl⟩, Sym2.mem_map.2 ⟨x, hx, rfl⟩⟩

theorem edeg_lift_of_not_mem (F : Finset (Sym2 S)) {x : W} (hx : x ∉ S) : edeg (lift S F) x = 0 := by
  unfold edeg
  rw [card_eq_zero, filter_eq_empty_iff]
  intro e he hxe
  exact hx (lift_vertex he x hxe)

end BKLOT
