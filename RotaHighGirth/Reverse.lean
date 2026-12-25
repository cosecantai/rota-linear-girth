module

public import RotaHighGirth.Count

@[expose] public section
namespace RotaHighGirth
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n : ℕ}

namespace Active
variable (F : Active M n)

def fixed (i : E) := insert (F.b i) (F.A.erase i)

noncomputable def eligible (i : E) := F.I.filter fun x =>
    i ≠ x ∧ x ∉ M.closure (F.B.erase (F.b i)) ∧ ¬Essential M (F.moved i) (F.b x)

theorem movedClosure {i : E} (hi : i ∈ F.I) :
    M.closure (F.moved i) = M.closure (F.B.erase (F.b i)) := by
  rw [moved,coe_insert,closure_insert_eq_of_mem_closure (F.transfer i hi)]

theorem remaining (rk : M.eRank = n) (hg : HighGirth M n) (ne : F.I.Nonempty) :
    ∃ i ∈ F.I, (F.I \ F.eligible i).card ≤ 3 := by
  obtain ⟨i,hi,hex⟩ := F.reverseIndex rk hg ne
  let L := F.I.filter fun x => Essential M (F.moved i) (F.b x)
  let W := F.I.filter fun x => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))
  have small : L.card ≤ 1 := by
    have := essentialBound hg (F.movedDep hi) L F.b
      (F.inj.mono (coe_subset.mpr (filter_subset _ _))) (fun _ h => (mem_filter.mp h).2)
    have := F.movedSize rk hi
    omega
  have sub : F.I \ F.eligible i ⊆ insert i (W ∪ L) := by
    intro x hx
    obtain ⟨hxI,hbad⟩ := mem_sdiff.mp hx
    by_cases h : i = x
    · simp [h]
    apply mem_insert_of_mem
    by_cases he : x ∈ M.closure (F.B.erase (F.b i))
    · exact mem_union_left _ (mem_filter.mpr ⟨hxI,h,he⟩)
    apply mem_union_right
    exact mem_filter.mpr ⟨hxI,by
      by_contra H
      exact hbad (mem_filter.mpr ⟨hxI,h,he,H⟩)⟩
  refine ⟨i,hi, (card_le_card sub).trans ((card_insert_le ..).trans ?_)⟩
  change W.card ≤ 1 at hex
  have := card_union_le W L
  omega

theorem movedDelete (rk : M.eRank = n) {i : E} (hi : i ∈ F.I)
    {b : E} (hb : b ∈ F.moved i) (he : ¬Essential M (F.moved i) b) :
    M.Indep ((F.moved i).erase b) := by
  have hcl : b ∈ M.closure ((F.moved i).erase b) := by
    by_contra bad
    exact he ⟨hb,bad⟩
  have h1 := closure_insert_eq_of_mem_closure hcl
  rw [← coe_insert,insert_erase hb,F.movedClosure hi] at h1
  have h2 := congrArg M.eRk h1
  have h3 := F.base.indep.subset
    (coe_subset.mpr (show F.B.erase (F.b i) ⊆ F.B from erase_subset _ _))
  rw [M.eRk_closure_eq, M.eRk_closure_eq, h3.eRk_eq_encard] at h2
  apply (indep_iff_eRk_eq_encard_of_finite (finite_toSet _)).mpr
  rw [← h2,Set.encard_coe_eq_coe_finsetCard,Set.encard_coe_eq_coe_finsetCard,
    card_erase_of_mem hb,card_erase_of_mem (mem_sdiff.mp (F.dst i hi)).1,
    F.movedSize rk hi,baseSize rk F.base]

/-- A reversal uses exactly the original paths still active, in the opposite
orientation. -/
structure ReverseAt (i : E) (F' : Active M n) : Prop where
  first : F'.A = F.moved i
  second : F'.B = F.fixed i
  paths : F'.I = (F.eligible i).image F.b
  endpts : ∀ x ∈ F.eligible i, F'.b (F.b x) = x
  rows : ∀ x ∈ F.eligible i, F'.P (F.b x) = F.P x

theorem flip (rk : M.eRank = n) {i : E} (hi : i ∈ F.I)
    (block : ∀ x ∈ F.eligible i, F.b x ∈ F.K i x) :
    ∃ F' : Active M n, F.ReverseAt i F' := by
  let _ : Nonempty E := ⟨i⟩
  let r := Function.invFunOn F.b (F.I : Set E)
  let J := (F.eligible i).image F.b
  have sub : F.eligible i ⊆ F.I := filter_subset _ _
  have inv (x : E) (hx : x ∈ F.eligible i) : r (F.b x) = x :=
    F.inj.leftInvOn_invFunOn (sub hx)
  have src (x : E) (hx : x ∈ F.eligible i) : F.b x ∈ F.moved i \ F.fixed i := by
    have h := mem_sdiff.mp (F.dst _ (sub hx))
    have ne : F.b x ≠ F.b i :=
      fun eq => (mem_filter.mp hx).2.1 (F.inj hi (sub hx) eq.symm)
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,h.1⟩),by
      simp [fixed,ne,h.2]⟩
  have dst (x : E) (hx : x ∈ F.eligible i) : x ∈ F.fixed i \ F.moved i := by
    have h := mem_sdiff.mp (F.src (sub hx))
    have ne := (mem_filter.mp hx).2.1.symm
    exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,h.1⟩),by
      simp [moved,ne,h.2]⟩
  have map (b : E) (hb : b ∈ J) : r b ∈ F.eligible i ∧ F.b (r b) = b := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    rw [inv x hx]
    exact ⟨hx,rfl⟩
  have rinj : Set.InjOn r J := by
    intro a ha b hb h
    exact (map a ha).2.symm.trans ((congrArg F.b h).trans (map b hb).2)
  have ground := (F.movedDep hi).subset_ground
  refine ⟨⟨F.moved i,F.fixed i,J,r,F.P ∘ r,F.movedSize rk hi,ground,F.repair rk hi hi,
      ?_, ?_, rinj, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact src _ hx
  · exact fun b hb => dst _ (map b hb).1
  · intro b hb c hc ne
    exact F.disj (sub (map b hb).1) (sub (map c hc).1) (fun h => ne (rinj hb hc h))
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    exact F.movedDelete rk hi (mem_sdiff.mp (src _ hx)).1 (mem_filter.mp hx).2.2.2
  · intro b hb
    rw [F.movedClosure hi]
    exact (mem_filter.mp (map b hb).1).2.2.1
  · intro b hb
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
    have ne := (mem_filter.mp hx).2.1
    have hbx : F.b i ≠ x := fun h => (mem_sdiff.mp (F.dst _ hi)).2
      (h.symm ▸ (mem_sdiff.mp (F.src (sub hx))).1)
    rw [inv _ hx,fixed,erase_insert_of_ne hbx,erase_right_comm]
    have h := block x hx
    rw [K,erase_insert_of_ne (show F.b i ≠ i from fun eq =>
      (mem_sdiff.mp (F.dst _ hi)).2 (eq.symm ▸ (mem_sdiff.mp (F.src hi)).1))] at h
    exact h
  · exact ⟨rfl,rfl,rfl,inv,fun x hx => congrArg F.P (inv x hx)⟩

theorem reverseBounds (rk : M.eRank = n) {i : E}
    {F' : Active M n} (rev : F.ReverseAt i F') (loss : (F.I \ F.eligible i).card ≤ 3)
    {C : Finset E} (size : C.card = n) :
    F.I.card ≤ F'.I.card + 3 ∧ (F.missing C).card ≤ (F'.missing C).card + 3 ∧
      F.I.card ≤ (C \ F.B).card + (C \ F'.B).card + 1 := by
  have sub : F.eligible i ⊆ F.I := filter_subset _ _
  constructor
  · rw [rev.paths,card_image_iff.mpr (F.inj.mono (coe_subset.mpr sub))]
    have := card_sdiff_add_card_eq_card sub
    omega
  constructor
  · let T := F.missing C ∩ F.eligible i
    have subT : T ⊆ F.eligible i := inter_subset_right
    have m : T.image F.b ⊆ F'.missing C := by
      intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      have he := subT hx
      have h := (mem_filter.mp (mem_inter.mp hx).1).2
      refine mem_filter.mpr ⟨?_,h.2,?_⟩
      · rw [rev.paths]; exact mem_image_of_mem _ he
      · rw [rev.endpts x he]; exact h.1
    have hcard := card_le_card m
    rw [card_image_iff.mpr (F.inj.mono (coe_subset.mpr (subT.trans sub)))] at hcard
    have omitBound : (F.missing C \ F.eligible i).card ≤ 3 :=
      (card_le_card (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _))).trans loss
    have := card_sdiff_add_card_inter (F.missing C) (F.eligible i)
    dsimp [T] at hcard
    omega
  · have subI : F.I ⊆ insert i ((C \ F.B) ∪ (F'.B \ C)) := by
      intro x hx
      by_cases ne : x = i
      · simp [ne]
      obtain ⟨ha,hb⟩ := mem_sdiff.mp (F.src hx)
      apply mem_insert_of_mem
      by_cases hc : x ∈ C
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hc,hb⟩)
      · apply mem_union_right
        rw [rev.second]
        exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,ha⟩),hc⟩
    have le := (card_le_card subI).trans (card_insert_le ..)
    have u := card_union_le (C \ F.B) (F'.B \ C)
    rw [card_sdiff_comm ((baseSize rk F'.base).trans size.symm)] at u
    omega

end Active
end RotaHighGirth
