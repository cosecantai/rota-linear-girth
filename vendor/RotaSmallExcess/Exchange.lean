module

public import RotaSmallExcess.Allocation
public import Mathlib.Data.Fintype.BigOperators

/-! Multiple symmetric exchange for overlapping bases. The `Bool` tag distinguishes
the two original copies of a common label. Prescribe the destination of all
copies in the first basis. Leave the second basis completely flexible. -/

@[expose] public section

open Finset RotaAllocation

namespace RotaSmallExcess
variable {E : Type*} [DecidableEq E]

private def tags (b : Bool) (A : Finset E) := A.image (Prod.mk b)

@[simp] private theorem tag_mem (b : Bool) (A : Finset E) (z : Bool × E) :
    z ∈ tags b A ↔ z.1 = b ∧ z.2 ∈ A := by
  rcases z with ⟨i,e⟩
  simp [tags, eq_comm, and_comm]

private theorem tag_card (b : Bool) (A : Finset E) : (tags b A).card = A.card :=
  card_image_of_injective _ (fun _ _ h => congrArg Prod.snd h)

private theorem tag_base (M : Matroid E) (b : Bool) (A : Finset E)
    (ha : M.IsBase (A : Set E)) (U : Finset (Bool × E)) :
    occRank M Prod.snd (U ∩ tags b A) = (U ∩ tags b A).card := by
  have sub : Prod.snd '' (↑(U ∩ tags b A) : Set (Bool × E)) ⊆ (A : Set E) := by
    rintro _ ⟨z,hz,rfl⟩
    exact ((tag_mem b A z).mp (mem_inter.mp hz).2).2
  have inj : Set.InjOn Prod.snd (↑(U ∩ tags b A) : Set (Bool × E)) := by
    intro x hx y hy eq
    exact Prod.ext (((tag_mem b A x).mp (mem_inter.mp hx).2).1.trans
      ((tag_mem b A y).mp (mem_inter.mp hy).2).1.symm) eq
  have e := occRank_cast M Prod.snd (U ∩ tags b A)
  rw [(ha.indep.subset sub).eRk_eq_encard, inj.encard_image, Set.encard_coe_eq_coe_finsetCard] at e
  exact_mod_cast e

private theorem tag_split (A B : Finset E) :
    (tags true A ∪ tags false B).card = A.card + B.card := by
  rw [card_union_of_disjoint, tag_card, tag_card]
  exact disjoint_left.mpr fun z h h' => Bool.noConfusion
    (((tag_mem true A z).mp h).1.symm.trans ((tag_mem false B z).mp h').1)

private theorem tag_project (A B : Finset E) :
    Prod.snd '' (↑(tags true A ∪ tags false B) : Set (Bool × E)) = ↑(A ∪ B) := by
  ext e
  simp [Set.mem_image, Prod.exists, or_comm]

/-- Multiple symmetric exchange, including bases with shared elements. -/
theorem multipleExchange (M : Matroid E) (A B F : Finset E) (ha : M.IsBase (A : Set E))
    (hb : M.IsBase (B : Set E)) (hf : F ⊆ A) :
    ∃ G ⊆ B, M.IsBase (↑((A \ F) ∪ G) : Set E) ∧
      M.IsBase (↑((B \ G) ∪ F) : Set E) ∧ G.card = F.card := by
  let D := tags true A ∪ tags false B
  let P (j : Bool) := tags true (if j then A \ F else F) ∪ tags false B
  have feasible (j : Bool) : P j ⊆ D := by
    intro z hz
    simp only [P, D, mem_union, tag_mem] at *
    rcases hz with ⟨h,hz⟩ | h
    · left
      refine ⟨h,?_⟩
      split at hz
      · exact (mem_sdiff.mp hz).1
      · exact hf hz
    · exact Or.inr h
  have law := occRank_law M (@Prod.snd Bool E)
  have hall (U : Finset (Bool × E)) (hu : U ⊆ D) :
      U.card ≤ ∑ j, occRank M Prod.snd (U ∩ P j) := by
    rw [Fintype.sum_bool]
    apply le_trans _ (law.sub (U ∩ P true) (U ∩ P false))
    have left : U ∩ tags false B ⊆ (U ∩ P true) ∩ (U ∩ P false) := by
      intro z hz
      simp only [mem_inter, P, mem_union] at *
      tauto
    have right : U ∩ tags true A ⊆ (U ∩ P true) ∪ (U ∩ P false) := by
      intro z hz
      simp [P] at hz ⊢
      by_cases h : z.2 ∈ F <;> simp [h, hz.1, hz.2.1, hz.2.2]
    apply le_trans _ (Nat.add_le_add (law.mono left) (law.mono right))
    rw [tag_base M _ B hb, tag_base M _ A ha]
    refine le_trans (card_le_card ?_) (card_union_le _ _)
    intro z hz
    exact (mem_union.mp (hu hz)).elim
      (fun h => mem_union.mpr (Or.inr (mem_inter.mpr ⟨hz,h⟩)))
      (fun h => mem_union.mpr (Or.inl (mem_inter.mpr ⟨hz,h⟩)))
  have rank := ha.encard_eq_eRank.symm
  rw [Set.encard_coe_eq_coe_finsetCard] at rank
  have ab := hb.encard_eq_encard_of_isBase ha
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at ab
  have eq : B.card = A.card := by exact_mod_cast ab
  have size : D.card = Fintype.card Bool * A.card := by
    unfold D
    rw [tag_split, eq, Fintype.card_bool, two_mul]
  obtain ⟨Q,part,sub,base⟩ := selectBases D P M Prod.snd _ rank size feasible hall
  let G := B.filter (fun e => (false,e) ∈ Q true)
  have mem (z : Bool × E) : z ∈ Q false ↔ z ∈ D ∧ z ∉ Q true := by
    constructor
    · intro h
      refine ⟨part.1 false h, fun ht => ?_⟩
      have := (part.2 z (part.1 false h)).unique h ht
      contradiction
    · rintro ⟨hd,ht⟩
      obtain ⟨j,hj,_⟩ := part.2 z hd
      cases j
      · exact hj
      · contradiction
  have yes : Q true = tags true (A \ F) ∪ tags false G := by
    ext ⟨i,e⟩
    have h₁ := @sub true (i,e)
    have h₂ := @sub false (i,e)
    rw [mem] at h₂
    cases i <;> simp [P,D,G] at h₁ h₂ ⊢ <;> tauto
  have no : Q false = tags true F ∪ tags false (B \ G) := by
    ext ⟨i,e⟩
    rw [mem, yes]
    have he : e ∈ F → e ∈ A := fun he => hf he
    have hg : e ∈ G → e ∈ B := fun he => (mem_filter.mp he).1
    cases i <;> simp [D]
    tauto
  have good := (base true).2.2
  have good' := (base false).2.2
  have count := (base true).1
  rw [yes, tag_project] at good
  rw [no, tag_project, union_comm] at good'
  rw [yes, tag_split] at count
  exact ⟨G, filter_subset .., good, good', Nat.add_left_cancel (count.trans
    (card_sdiff_add_card_eq_card hf).symm)⟩

end RotaSmallExcess
