module
public import RotaHighGirth.GrowingBudget
public import Mathlib.Logic.Equiv.Fintype
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Finset.Max

/-! The swap argument is on a finite set of bijections. For an illegal
transposition use the identity instead. Each slot of a test contributes
many legal improvements. A loss can only touch a slot already successful. -/

@[expose] public section
namespace RotaHighGirth.Growing
open Finset
open scoped Classical
variable {X : Type*} {s : ℕ} {P : (Fin s ≃ X) → Prop}
variable {π : Fin s ≃ X} {i j : Fin s}

noncomputable def swapIf (P : (Fin s ≃ X) → Prop) (π : Fin s ≃ X) (i j : Fin s) : Fin s ≃ X :=
  let π' := (Equiv.swap i j).trans π
  if P π' then π' else π

theorem admissible (ok : P π) (i j : Fin s) : P (swapIf P π i j) := by
  unfold swapIf
  dsimp only
  split <;> assumption

noncomputable def scored (a : Fin s → X → Prop) (π : Fin s ≃ X) :=
  univ.filter (fun i => a i (π i))

variable {a : Fin s → X → Prop}

theorem unchanged (P : (Fin s ≃ X) → Prop) (π : Fin s ≃ X)
    {l : Fin s} (hi : l ≠ i) (hj : l ≠ j) : swapIf P π i j l = π l := by
  simp only [swapIf]
  split
  · simp [Equiv.swap_apply_of_ne_of_ne hi hj]
  · rfl

theorem twoLost (P : (Fin s ≃ X) → Prop) (a : Fin s → X → Prop)
    (π : Fin s ≃ X) (i j : Fin s) :
    (scored a π).card ≤ (scored a (swapIf P π i j)).card + 2 := by
  have sub : scored a π ⊆ insert i (insert j (scored a (swapIf P π i j))) := by
    intro l hl
    by_cases hi : l = i
    · exact mem_insert.mpr (.inl hi)
    by_cases hj : l = j
    · exact mem_insert.mpr (.inr (mem_insert.mpr (.inl hj)))
    refine mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,?_⟩))))
    rw [unchanged P π hi hj]
    exact (mem_filter.mp hl).2
  have := card_le_card sub
  have := card_insert_le i (insert j (scored a (swapIf P π i j)))
  have := card_insert_le j (scored a (swapIf P π i j))
  omega

theorem noLoss (P : (Fin s ≃ X) → Prop) (hi : i ∉ scored a π) (hj : j ∉ scored a π) :
    scored a π ⊆ scored a (swapIf P π i j) := by
  intro l hl
  have li : l ≠ i := by rintro rfl; exact hi hl
  have lj : l ≠ j := by rintro rfl; exact hj hl
  apply mem_filter.mpr
  rw [unchanged P π li lj]
  exact mem_filter.mp hl

/-- Double the drop in potential pays at least one unit per new success
minus seven units per touched old success, in units of the current weight. -/
theorem swapChange (P : (Fin s ≃ X) → Prop) (a : Fin s → X → Prop)
    (π : Fin s ≃ X) (i j : Fin s) (f : ℕ → ℝ) (pos : ∀ g, 0 ≤ f g)
    (drop : ∀ {g g'}, g+1 ≤ g' → 2 * f g' ≤ f g)
    (rise : ∀ {g g'}, g ≤ g'+2 → f g' ≤ 4 * f g) :
    ((if i ∈ scored a (swapIf P π i j) then (1:ℝ) else 0) -
      7 * ((if i ∈ scored a π then (1:ℝ) else 0) + (if j ∈ scored a π then (1:ℝ) else 0))) *
        f (scored a π).card ≤
      2 * (f (scored a π).card - f (scored a (swapIf P π i j)).card) := by
  have le := rise (twoLost P a π i j)
  have hp := pos (scored a π).card
  by_cases hi : i ∈ scored a π
  · rw [ite_eq_left hi]
    split_ifs <;> linarith
  rw [ite_eq_right hi]
  by_cases hj : j ∈ scored a π
  · rw [ite_eq_left hj]
    split_ifs <;> linarith
  rw [ite_eq_right hj]
  have sub := noLoss P hi hj
  by_cases hit : i ∈ scored a (swapIf P π i j)
  · rw [ite_eq_left hit]
    have step := card_le_card (insert_subset hit sub)
    rw [card_insert_of_notMem hi] at step
    linarith only [drop step]
  rw [ite_eq_right hit]
  rcases (card_le_card sub).eq_or_lt with e|e
  · rw [e]
    ring_nf
    exact le_rfl
  linarith only [drop e,hp]

theorem realCount (p : Fin s → Prop) [DecidablePred p] :
    ∑ j, (if p j then (1:ℝ) else 0) = ((univ.filter p).card : ℝ) := by
  simp

theorem swapSum (P : (Fin s ≃ X) → Prop) (a : Fin s → X → Prop)
    (π : Fin s ≃ X) (h : ℕ)
    (many : ∀ i, h ≤ (univ.filter fun j => i ∈ scored a (swapIf P π i j)).card)
    (f : ℕ → ℝ) (pos : ∀ g, 0 ≤ f g)
    (drop : ∀ {g g'}, g+1 ≤ g' → 2 * f g' ≤ f g)
    (rise : ∀ {g g'}, g ≤ g'+2 → f g' ≤ 4 * f g) :
    (s:ℝ) * ((h - 14*((scored a π).card:ℝ)) * f (scored a π).card) ≤
      ∑ i, ∑ j, 2 * (f (scored a π).card - f (scored a (swapIf P π i j)).card) := by
  let U := scored a π
  let hit (i j : Fin s) := i ∈ scored a (swapIf P π i j)
  have scores : (∑ i, if i ∈ U then (1:ℝ) else 0) = (U.card:ℝ) := by
    rw [realCount (fun i => i ∈ U),filter_mem_eq_inter,univ_inter]
  have total : (s:ℝ)*h ≤ ∑ i, ∑ j, if hit i j then (1:ℝ) else 0 := by
    have each (i : Fin s) : (h:ℝ) ≤ ∑ j, if hit i j then (1:ℝ) else 0 := by
      rw [realCount (hit i)]
      exact_mod_cast many i
    simpa using sum_le_sum (s := univ) fun i _ => each i
  refine le_trans ?_ (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    swapChange P a π i j f pos @drop @rise)
  change (s:ℝ) * ((h - 14*(U.card:ℝ)) * f U.card) ≤
    ∑ i, ∑ j, ((if hit i j then (1:ℝ) else 0) -
      7 * ((if i ∈ U then (1:ℝ) else 0) + (if j ∈ U then (1:ℝ) else 0))) * f U.card
  simp only [← sum_mul,sum_sub_distrib,← mul_sum,sum_add_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,scores]
  linarith only [mul_le_mul_of_nonneg_right total (pos U.card)]


/-- Minimize the total cost over admissible permutations and sum the local
inequalities over all ordered pairs. There is no distributional assumption
on the success sets for different tests. -/
theorem minimizeSwaps {T : Type*} [Fintype T] [Fintype X]
    (posS : 1 ≤ s) (P : (Fin s ≃ X) → Prop) (start : ∃ π, P π)
    (a : T → Fin s → X → Prop) (h : T → ℕ)
    (many : ∀ π, P π → ∀ t i, h t ≤
      (univ.filter fun j => i ∈ scored (a t) (swapIf P π i j)).card)
    (f : T → ℕ → ℝ) (pos : ∀ t g, 0 ≤ f t g)
    (drop : ∀ t {g g'}, g+1 ≤ g' → 2 * f t g' ≤ f t g)
    (rise : ∀ t {g g'}, g ≤ g'+2 → f t g' ≤ 4 * f t g) :
    ∃ π, P π ∧ (∑ t, ((h t:ℝ) - 14*(scored (a t) π).card) * f t (scored (a t) π).card) ≤ 0 := by
  classical
  let cost (π : Fin s ≃ X) := ∑ t, f t (scored (a t) π).card
  let feasible := univ.filter P
  have non : feasible.Nonempty := by
    obtain ⟨π,ok⟩ := start
    exact ⟨π,mem_filter.mpr ⟨mem_univ _,ok⟩⟩
  obtain ⟨π,hπ,opt⟩ := exists_min_image feasible cost non
  have ok := (mem_filter.mp hπ).2
  refine ⟨π,ok,?_⟩
  have moves (i j : Fin s) : ∑ t, 2 * (f t (scored (a t) π).card -
      f t (scored (a t) (swapIf P π i j)).card) ≤ 0 := by
    rw [← mul_sum,sum_sub_distrib]
    have step := opt _ (mem_filter.mpr ⟨mem_univ _,admissible ok i j⟩)
    unfold cost at step
    linarith only [step]
  have total := sum_le_sum (s := univ) (fun t _ =>
    swapSum P (a t) π (h t) (many π ok t) (f t) (pos t) (drop t) (rise t))
  rw [← mul_sum,sum_comm (s := (univ : Finset T))] at total
  have hp : (0:ℝ) < s := Nat.cast_pos.mpr posS
  apply nonpos_of_mul_nonpos_right _ hp
  refine total.trans (sum_nonpos ?_)
  intro i _
  rw [sum_comm]
  exact sum_nonpos (fun j _ => moves i j)

end RotaHighGirth.Growing
