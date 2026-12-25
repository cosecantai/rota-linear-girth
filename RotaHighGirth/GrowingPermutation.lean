module
public import RotaHighGirth.GrowingSwaps
public import RotaHighGirth.GrowingWeights
public import RotaHighGirth.GrowingChoices
public import RotaHighGirth.GrowingCompletion

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {q k s b n : ℕ}
variable {G W Z : Finset E} {A : Fin s → Set E} {P : Fin s → Finset E}

def legal (P : Fin s → Finset E) (π : Fin s ≃ ↥W) := ∀ i, (π i : E) ∉ P i

def success (M : Matroid E) (G Z W : Finset E) (A : Fin s → Set E)
    (i : Fin s) (w : ↥W) : Prop := (w:E) ∈ savingChoices M G Z (A i) W

theorem countLegalMoves (π : Fin s ≃ ↥W) (ok : legal P π)
    (gW : (W : Set E) ⊆ M.E) (i : Fin s) (phys : (P i : Set E) ⊆ A i)
    (blocked : (univ.filter fun j => (π i : E) ∈ P j).card ≤ b)
    (good : 100*q*Z.card+b ≤ (savingChoices M G Z (A i) W).card)
    (room : 100*q*Z.card+b ≤ (W \ P i).card) :
    100*q*Z.card ≤ (univ.filter fun j =>
      i ∈ scored (success M G Z W A) (swapIf (legal P) π i j)).card := by
  have h := savingPartners π P i (legalSavingChoices gW phys good room) blocked
  apply le_trans (Nat.le_of_add_le_add_right h)
  apply card_le_card
  intro j hj
  obtain ⟨uj,mem,free⟩ := mem_filter.mp hj
  obtain ⟨chosen,allow⟩ := mem_sdiff.mp mem
  have valid : legal P ((Equiv.swap i j).trans π) := by
    intro l
    by_cases li : l = i
    · simpa only [li,Equiv.trans_apply,Equiv.swap_apply_left] using allow
    by_cases lj : l = j
    · simpa only [lj,Equiv.trans_apply,Equiv.swap_apply_right] using free
    simpa only [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne li lj] using ok l
  refine mem_filter.mpr ⟨uj,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
  simpa only [success,swapIf,ite_eq_left valid,Equiv.trans_apply,
    Equiv.swap_apply_left] using chosen

/-- Deterministic replacement for the permutation estimate in Part I.4.
All tests are met by one legal permutation, without a later collision repair. -/
theorem permuteRow (hq : 1 ≤ q) (hs : 1 ≤ s) (few : 2*G.card*s ≤ 2^q)
    (gW : (W : Set E) ⊆ M.E) (phys : ∀ i, (P i : Set E) ⊆ A i)
    (start : ∃ π : Fin s ≃ ↥W, legal P π)
    (blocked : ∀ w ∈ W, (univ.filter fun j => w ∈ P j).card ≤ b)
    (room : ∀ i, 100*q*(2*k)+b ≤ (W \ P i).card)
    (good : ∀ Z ⊆ G, Z.Nonempty → Z.card ≤ 2*k → ∀ i,
      100*q*Z.card+b ≤ (savingChoices M G Z (A i) W).card) :
    ∃ π : Fin s ≃ ↥W, legal P π ∧ ∀ Z ⊆ G, Z.card ≤ 2*k →
      q*Z.card ≤ (scored (success M G Z W A) π).card := by
  let T := G.powerset.filter fun Z => Z.Nonempty ∧ Z.card ≤ 2*k
  let a (z : ↥T) := success M G z.val W A
  have sub (Z : Finset E) (hz : Z ∈ T) := mem_powerset.mp (mem_filter.mp hz).1
  have ne (Z : Finset E) (hz : Z ∈ T) := (mem_filter.mp hz).2.1
  have many (π : Fin s ≃ ↥W) (ok : legal P π) (z : ↥T) (i : Fin s) :
      100*q*z.val.card ≤ (univ.filter fun j =>
        i ∈ scored (a z) (swapIf (legal P) π i j)).card := by
    have bound := (mem_filter.mp z.property).2.2
    exact countLegalMoves π ok gW i (phys i) (blocked _ (π i).property)
      (good _ (sub _ z.property) (ne _ z.property) bound i)
      ((Nat.add_le_add_right (Nat.mul_le_mul_left (100*q) bound) b).trans (room i))
  obtain ⟨π,ok,opt⟩ := minimizeSwaps hs (legal P) start a (fun z => 100*q*z.val.card)
    many (fun z => weight q z.val.card) (fun _ _ => weight_nonneg ..)
    (fun _ {_ _} h => weight_drop h) (fun _ {_ _} h => weight_rise h)
  have enough : ∀ z : ↥T, q*z.val.card ≤ (scored (a z) π).card := by
    apply stationary (z := fun z : ↥T => z.val.card) (g := fun z => (scored (a z) π).card)
      hq hs (fun z => card_pos.mpr (ne _ z.property)) _
      (subsetWeightSumType few sub ne)
    · simpa only [Nat.cast_mul,Nat.cast_ofNat] using opt
    · intro z
      simpa using card_le_univ (scored (a z) π)
  refine ⟨π,ok,?_⟩
  intro Z hz small
  rcases Z.eq_empty_or_nonempty with empty|non
  · simp [empty]
  exact enough ⟨Z,mem_filter.mpr ⟨mem_powerset.mpr hz,non,small⟩⟩


/-- Hall gives the initial legal permutation when each slot has at least
as many choices as the largest number of slots forbidding a single label. -/
theorem startRow (size : W.card = s)
    (blocked : ∀ w ∈ W, (univ.filter fun j => w ∈ P j).card ≤ b)
    (room : ∀ i, b ≤ (W \ P i).card) : ∃ π : Fin s ≃ ↥W, legal P π := by
  let options (i : Fin s) := W \ P i
  have hall (T : Finset (Fin s)) : T.card ≤ (T.biUnion options).card := by
    by_cases small : T.card ≤ b
    · rcases T.eq_empty_or_nonempty with rfl|⟨i,hi⟩
      · simp
      exact small.trans ((room i).trans (card_le_card fun _ hx =>
        mem_biUnion.mpr ⟨i,hi,hx⟩))
    have sub : W ⊆ T.biUnion options := by
      intro w hw
      by_contra missing
      have ban : T ⊆ (univ.filter fun j => w ∈ P j) := by
        intro j hj
        exact mem_filter.mpr ⟨mem_univ _, by
          by_contra good
          exact missing (mem_biUnion.mpr ⟨j,hj,mem_sdiff.mpr ⟨hw,good⟩⟩)⟩
      exact small ((card_le_card ban).trans (blocked w hw))
    have ub := card_le_univ T
    rw [Fintype.card_fin] at ub
    exact (ub.trans_eq size.symm).trans (card_le_card sub)
  obtain ⟨f,inj,mem⟩ := (all_card_le_biUnion_card_iff_existsInjective' options).mp hall
  let g (i : Fin s) : ↥W := ⟨f i,(mem_sdiff.mp (mem i)).1⟩
  have gi : Function.Injective g := fun i j eq => inj (congrArg Subtype.val eq)
  have bij : Function.Bijective g :=
    (Fintype.bijective_iff_injective_and_card g).mpr
      ⟨gi,by rw [Fintype.card_fin,Fintype.card_coe,size]⟩
  exact ⟨Equiv.ofBijective g bij,fun i => (mem_sdiff.mp (mem i)).2⟩

/-- The rank projection gives the per-slot choice bound. Hall supplies the
initial row. One permutation then meets all the deletion targets. -/
theorem arrangeExceptional (hq : 1 ≤ q) (hs : 1 ≤ s) (few : 2*G.card*s ≤ 2^q)
    (size : W.card = s) (gW : (W : Set E) ⊆ M.E) (phys : ∀ i, (P i : Set E) ⊆ A i)
    (blocked : ∀ w ∈ W, (univ.filter fun j => w ∈ P j).card ≤ b)
    (room : ∀ i, 100*q*(2*k)+b ≤ (W \ P i).card)
    (span : ∀ i, M.Spanning ((G : Set E) ∪ A i))
    (choices : ∀ C : Set E, M.Spanning ((G : Set E) ∪ C) →
      ∀ Z ⊆ G, Z.Nonempty → Z.card ≤ 2*k →
        (100*q+b)*Z.card < (savingChoices M G Z C W).card) :
    ∃ π : Fin s ≃ ↥W, legal P π ∧ ∀ Z ⊆ G, Z.card ≤ 2*k →
      q*Z.card ≤ (scored (success M G Z W A) π).card := by
  have start := startRow size blocked (fun i => (Nat.le_add_left _ _).trans (room i))
  apply permuteRow hq hs few gW phys start blocked room
  intro Z sub ne lim i
  have h := choices _ (span i) _ sub ne lim
  rw [Nat.add_mul] at h
  have hb := Nat.mul_le_mul_left b (card_pos.mpr ne)
  omega

/-- Transfer a slot-level saving guarantee to the small-deletion test of
Part I.6. Every later column may contain additional labels. -/
theorem enoughHits {I : Type*} {D : Finset I} {p : I → E} {S V : Fin n → Finset E}
    {π : Fin s ≃ ↥W} (wins : ∀ Z ⊆ G, Z.card ≤ 2*k →
      q*Z.card ≤ (scored (success M G Z W A) π).card)
    (slots : Fin s → Fin n) (inj : Function.Injective slots)
    (held : ∀ i, insert (π i : E) (A i) ⊆ (↑(S (slots i) ∪ V (slots i)) : Set E))
    (ground : ∀ j, (↑(S j ∪ V j) : Set E) ⊆ M.E)
    (copies : ∀ Z ⊆ G, n*Z.card ≤ supply D p Z + q*Z.card)
    (Y : Finset E) (small : Y.card ≤ 2*k) :
    n*(Y ∩ G).card ≤ supply D p (Y ∩ G) +
      (univ.filter fun j => Saves M G (S j) (V j) Y).card := by
  let U := scored (success M G (Y ∩ G) W A) π
  have sub : U.image slots ⊆ univ.filter fun j => Saves M G (S j) (V j) Y := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    have choice : (π i : E) ∈ savingChoices M G (Y ∩ G) (A i) W := (mem_filter.mp hi).2
    exact mem_filter.mpr ⟨mem_univ _,savingChoicePersists choice (held i) (ground _)⟩
  have high := card_le_card sub
  rw [card_image_of_injective _ inj] at high
  exact (copies _ inter_subset_right).trans (Nat.add_le_add_left
    ((wins _ inter_subset_right ((card_le_card inter_subset_left).trans small)).trans high) _)

end RotaHighGirth.Growing
