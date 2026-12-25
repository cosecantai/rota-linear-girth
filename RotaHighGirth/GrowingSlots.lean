module

public import RotaHighGirth.GrowingRecolour

/-!
# Assigning the final slots in each group

Order each group arbitrarily. For a label with d requests in the group,
use its requested occurrences in reverse order to fill the last d slots.
Row separation inside the group prevents any conflicts.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset
open scoped Classical

variable {C E K : Type*} [DecidableEq C] [DecidableEq E] [DecidableEq K]
variable {n h b : ℕ} {D : Finset C} {B : Fin n → Finset E} {g : C → K}

private noncomputable def order (F : Finset C) := Fintype.equivFinOfCardEq
  (α := ↥F) (Fintype.card_coe F)

private noncomputable def score (D : Finset C) (g : C → K) (j : C) : ℕ :=
  if hj : j ∈ D then
    (order (block D g j) ⟨j,mem_filter.mpr ⟨hj,rfl⟩⟩).val
  else 0

private theorem score_spec {j : C} (hj : j ∈ D) :
    score D g j < (block D g j).card := by
  unfold score
  rw [dite_eq_left hj]
  exact Fin.isLt _

private theorem score_inj {j k : C} (hj : j ∈ D) (hk : k ∈ D) (eq : g j = g k)
    (same : score D g j = score D g k) : j = k := by
  have aux {X Y : Finset C} (h : X = Y) (hx : j ∈ X) (hy : k ∈ Y)
      (rank : (order X ⟨j,hx⟩).val = (order Y ⟨k,hy⟩).val) : j = k := by
    subst Y
    exact congrArg Subtype.val ((order X).injective (Fin.ext rank))
  unfold score at same
  rw [dite_eq_left hj,dite_eq_left hk] at same
  exact aux (block_eq eq) _ _ same

private noncomputable def reserved (D : Finset C) (g : C → K) (b : ℕ) :=
  D.filter fun j => (block D g j).card ≤ score D g j + b

private theorem reserved_size [Fintype K] :
    (reserved D g b).card ≤ Fintype.card K * b := by
  let S := reserved D g b
  have each (a : K) : (S.filter fun j => g j = a).card ≤ b := by
    let c := (D.filter fun j => g j = a).card
    refine le_trans (b := (Ico (c-b) c).card)
      (card_le_card_of_injOn (score D g) ?_ ?_) (by rw [Nat.card_Ico]; omega)
    · intro j hj
      obtain ⟨js,grp⟩ := mem_filter.mp hj
      obtain ⟨jd,last⟩ := mem_filter.mp js
      have eq : (block D g j).card = c := by simp only [c,block,grp]
      have lt := score_spec (g := g) jd
      exact mem_Ico.mpr ⟨by omega,by omega⟩
    intro j hj k hk eq
    obtain ⟨js,gj⟩ := mem_filter.mp hj
    obtain ⟨ks,gk⟩ := mem_filter.mp hk
    exact score_inj (mem_filter.mp js).1 (mem_filter.mp ks).1 (gj.trans gk.symm) eq
  have total := sum_le_sum (s := univ) fun a _ => each a
  rw [sum_card_fiberwise_eq_card_filter] at total
  simpa [S] using total

omit [DecidableEq E] in
/-- Every label can supply distinct actual requests for its final slots. -/
private theorem slot_map (req : E → Finset C) (D : Finset C) (g : C → K) :
    ∃ f : E → C → C,
      (∀ e, ∀ j ∈ D, (block D g j).card ≤ score D g j + (req e ∩ block D g j).card →
        f e j ∈ req e ∩ block D g j) ∧
      ∀ e, ∀ j ∈ D, (block D g j).card ≤ score D g j + (req e ∩ block D g j).card →
        ∀ k ∈ D, (block D g k).card ≤ score D g k + (req e ∩ block D g k).card →
        f e j = f e k → j = k := by
  let f (e : E) (j : C) :=
    let d := (block D g j).card - 1 - score D g j
    let T := req e ∩ block D g j
    if h : d < T.card then ((order T).symm ⟨d,h⟩).val else j
  have occ (e : E) (j : C) (hj : j ∈ D)
      (last : (block D g j).card ≤ score D g j + (req e ∩ block D g j).card) :
      ∃ hm : f e j ∈ req e ∩ block D g j,
        (order (req e ∩ block D g j) ⟨f e j,hm⟩).val =
          (block D g j).card - 1 - score D g j := by
    have bound := score_spec (g := g) hj
    have lt : (block D g j).card - 1 - score D g j < (req e ∩ block D g j).card := by omega
    dsimp only [f]
    rw [dite_eq_left lt]
    exact ⟨Subtype.property _,by rw [Subtype.coe_eta,Equiv.apply_symm_apply]⟩
  refine ⟨f,fun e j hj last => (occ e j hj last).choose,?_⟩
  intro e j hj lj k hk lk same
  obtain ⟨mj,ej⟩ := occ e j hj lj
  obtain ⟨mk,ek⟩ := occ e k hk lk
  have eq := (mem_filter.mp (mem_inter.mp mj).2).2.symm.trans
    ((congrArg g same).trans (mem_filter.mp (mem_inter.mp mk).2).2)
  have be := block_eq (D := D) eq
  have lt := score_spec (g := g) hj
  have lt' := score_spec (g := g) hk
  have both : (block D g j).card - 1 - score D g j =
      (block D g k).card - 1 - score D g k := by
    rw [← ej,← ek]
    generalize block D g j = X at *
    generalize block D g k = Y at *
    subst Y
    exact congrArg (fun t => (order (req e ∩ X) t).val) (Subtype.ext same)
  exact score_inj hj hk eq (by rw [be] at lt both; omega)

/-- Proper partial colouring conditions on the marked entries. -/
structure Marked (B : Fin n → Finset E) (D : Finset C) (L : C → Finset (Fin n))
    (O : C → Fin n → E) : Prop where
  holds : ∀ j ∈ D, ∀ i ∈ L j, O j i ∈ B i
  inj : ∀ j ∈ D, Set.InjOn (O j) (L j)
  rowInj : ∀ j ∈ D, ∀ k ∈ D, ∀ i ∈ L j, i ∈ L k → O j i = O k i → j = k

variable {L : C → Finset (Fin n)} {O : C → Fin n → E}

/-- Transfer the marks to provisional slots. A row shared across groups
can keep its old label in each group, since the marks are proper. -/
private theorem provisional (marks : Marked B D L O)
    (sep : ∀ j ∈ D, ∀ k ∈ D, g j = g k → ∀ i ∈ L j, i ∈ L k → j = k)
    (load : ∀ j ∈ D, ∑ k ∈ block D g j, (L k).card ≤ h) :
    ∃ P : C → Finset (Fin n), ∃ A : C → Fin n → E, Marked B D P A ∧
      (∀ j ∈ D, (P j).card ≤ h) ∧
      ∀ e, ∀ j ∈ D, (block D g j).card ≤
        score D g j + (requests D L O e ∩ block D g j).card →
        ∃ i ∈ P j, A j i = e := by
  let req := requests D L O
  let needed (e : E) (j : C) := (block D g j).card ≤
    score D g j + (req e ∩ block D g j).card
  obtain ⟨f,place,distinct⟩ := slot_map req D g
  have row (e : E) (j : C) (hj : j ∈ D) (need : needed e j) :
      ∃ i ∈ L (f e j), O (f e j) i = e :=
    mem_image.mp (mem_filter.mp (mem_inter.mp (place e j hj need)).1).2
  let put (j : C) (i : Fin n) (e : E) := ∃ (hj : j ∈ D) (need : needed e j),
    (row e j hj need).choose = i
  let P (j : C) := univ.filter fun i => ∃ e, put j i e
  let A (j : C) (i : Fin n) := if h : i ∈ P j then (mem_filter.mp h).2.choose else O j i
  have get (j : C) (i : Fin n) (hi : i ∈ P j) : put j i (A j i) := by
    unfold A
    rw [dite_eq_left hi]
    exact (mem_filter.mp hi).2.choose_spec
  have data {j : C} {i : Fin n} {e : E} (hp : put j i e) :
      j ∈ D ∧ needed e j ∧ f e j ∈ D ∧ g (f e j) = g j ∧
      i ∈ L (f e j) ∧ O (f e j) i = e := by
    obtain ⟨hj,need,rfl⟩ := hp
    have mem := mem_filter.mp (mem_inter.mp (place e j hj need)).2
    exact ⟨hj,need,mem.1,mem.2,(row e j hj need).choose_spec⟩
  refine ⟨P,A,⟨?_,?_,?_⟩,?_,?_⟩
  · intro j hj i hi
    obtain ⟨_,_,mem,_,hm,eq⟩ := data (get j i hi)
    rw [← eq]
    exact marks.holds _ mem _ hm
  · intro j hj i hi k hk eq
    have p := get j i hi
    rw [eq] at p
    obtain ⟨_,_,ei⟩ := p
    obtain ⟨_,_,ek⟩ := get j k hk
    exact ei.symm.trans ek
  · intro j hj k hk i hi hki eq
    have p := get j i hi
    rw [eq] at p
    obtain ⟨_,nj,mj,_,lj,ej⟩ := data p
    obtain ⟨_,nk,mk,_,lk,ek⟩ := data (get k i hki)
    exact distinct _ j hj nj k hk nk (marks.rowInj _ mj _ mk _ lj lk (ej.trans ek.symm))
  · intro j hj
    have sub : P j ⊆ (block D g j).biUnion L := by
      intro i hi
      obtain ⟨_,_,mj,grp,lj,_⟩ := data (get j i hi)
      exact mem_biUnion.mpr ⟨_,mem_filter.mpr ⟨mj,grp⟩,lj⟩
    exact (card_le_card sub).trans (card_biUnion_le.trans (load j hj))
  intro e j hj need
  let i := (row e j hj need).choose
  have p : put j i e := ⟨hj,need,rfl⟩
  have hi : i ∈ P j := mem_filter.mpr ⟨mem_univ _,e,p⟩
  obtain ⟨_,_,mj,gj,lj,ej⟩ := data (get j i hi)
  obtain ⟨_,_,mk,gk,lk,ek⟩ := data p
  have same := sep _ mj _ mk (gj.trans gk.symm) i lj lk
  rw [same] at ej
  exact ⟨i,hi,ej.symm.trans ek⟩

/-- Extend a proper partial colouring by preserving its labels in each column.
Rows need only separate marks within each group of columns. -/
theorem extendGrouped [Fintype K] (marks : Marked B D L O)
    (width : D.card ≤ n) (near : n + Fintype.card K * b ≤ D.card+h)
    (size : ∀ i, (B i).card = D.card) (col : ∀ e, freq B e ≤ D.card)
    (spread : SpreadRows B (8*h+Fintype.card K*b))
    (sep : ∀ j ∈ D, ∀ l ∈ D, g j = g l → ∀ i ∈ L j, i ∈ L l → j = l)
    (load : ∀ j ∈ D, ∑ l ∈ block D g j, (L l).card ≤ h)
    (cap : ∀ e, ∀ j ∈ D, (requests D L O e ∩ block D g j).card ≤ b) :
    ∃ H : C → Fin n → E, (∀ j ∈ D, Function.Injective (H j)) ∧
      (∀ i, D.image (fun j => H j i) = B i) ∧
      ∀ e, ∀ j ∈ D, j ∈ requests D L O e → ∃ i, H j i = e := by
  let S := reserved D g b
  have sub : S ⊆ D := filter_subset ..
  have bound : S.card ≤ Fintype.card K*b := reserved_size
  have small : S.card ≤ h := by omega
  have spread' : SpreadRows B (8*h+S.card) := fun U sm =>
    (Nat.mul_le_mul_right n (Nat.add_le_add_left bound _)).trans (spread U sm)
  obtain ⟨P,A,ok,few,finals⟩ := provisional marks sep load
  obtain ⟨G,inj,rows,used,_⟩ := extendShort D S sub width (by omega) size col spread'
    P A (fun _ _ => ∅) (fun j hj => few j (sub hj))
    (fun j hj => ok.holds j (sub hj)) (fun j hj => ok.inj j (sub hj))
    (fun j hj l hl => ok.rowInj j (sub hj) l (sub hl))
    (by simp) (by simp [small]) (by simp [freq,small])
  refine recolour (g := g) (s := score D g) (requests D L O) inj rows
    (fun _ hj => score_spec hj) (fun _ hj _ hk => score_inj hj hk) ?_ ?_
  · intro e j hj
    obtain ⟨jd,hm⟩ := mem_filter.mp hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact mem_biUnion.mpr ⟨i,mem_univ _,marks.holds j jd i hi⟩
  intro e _ j hj miss
  apply lt_of_not_ge
  intro last
  have mem : j ∈ S := mem_filter.mpr ⟨hj,last.trans (Nat.add_le_add_left (cap e j hj) _)⟩
  obtain ⟨i,hi,eq⟩ := finals e j hj last
  exact miss ⟨i,(used j mem i hi).trans eq⟩

end RotaHighGirth.Growing.Request
