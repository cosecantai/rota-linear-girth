module
public import RotaHighGirth.Spread
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The integer threshold in the switching proof is equivalent to the
concentration bound stated using real powers, on the actual row union. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth
open Finset
variable {E : Type*} [DecidableEq E] {n : ℕ} {B : Fin n → Finset E}

theorem outside_plus_load (size : ∀ i, (B i).card = n) (U : Finset E) :
    outside B U + ∑ e ∈ U, freq B e = n*n := by
  have eq : (∑ e ∈ U, freq B e) = ∑ i, (B i ∩ U).card := by
    unfold freq
    simp_rw [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [← card_filter,filter_mem_eq_inter,inter_comm]
  rw [eq,outside,← sum_add_distrib]
  have row (i : Fin n) : (B i \ U).card + (B i ∩ U).card = n :=
    (card_sdiff_add_card_inter _ _).trans (size i)
  simp [row]

private theorem threshold_lt (d n : ℕ) :
    (d : ℝ) < 10^4 * (n : ℝ)^((9 : ℝ)/5) ↔ d^5 < 10^20 * n^9 := by
  let b := (10:ℝ)^4 * (n : ℝ)^((9 : ℝ)/5)
  have power : b^5 = (((10:ℕ)^20 * n^9 : ℕ) : ℝ) := by
    unfold b
    rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n),
      show (9:ℝ)/5 * (↑(5:ℕ) : ℝ) = ((9:ℕ) : ℝ) by norm_num,Real.rpow_natCast]
    push_cast
    ring
  have nn : 0 ≤ b := by unfold b; positivity
  change (d : ℝ) < b ↔ _
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_pow, ← power]
  exact ⟨fun h => pow_lt_pow_left₀ h (Nat.cast_nonneg _) (by decide),
    fun h => lt_of_not_ge fun k => h.not_ge (pow_le_pow_left₀ nn k _)⟩

/-- The statement quantifies over n labels actually occurring in the inputs.
Extra elements of the ambient type, including unused matroid elements, cannot
affect the answer. -/
theorem concentration_iff (hn : 0 < n) (size : ∀ i, (B i).card = n) :
    ¬ Spread B ↔ ∃ U ⊆ univ.biUnion B, U.card = n ∧
      (n : ℝ)^2 - 10^4 * (n : ℝ)^((9 : ℝ)/5) < ∑ e ∈ U, (freq B e : ℝ) := by
  have eq (U : Finset E) : (n : ℝ)^2 - 10^4 * (n : ℝ)^((9 : ℝ)/5) <
      ∑ e ∈ U, (freq B e : ℝ) ↔ (outside B U)^5 < 10^20*n^9 := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (outside_plus_load size U)
    push_cast at h
    rw [← threshold_lt, sq]
    constructor <;> intro <;> linarith
  constructor
  · intro h
    unfold Spread at h
    push Not at h
    obtain ⟨V,hV,lt⟩ := h
    let D := univ.biUnion B
    have sub (i : Fin n) : B i ⊆ D := fun e he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩
    have le : n ≤ D.card := (size ⟨0,hn⟩).symm.trans_le (card_le_card (sub _))
    obtain ⟨U,hU,hD,card⟩ := exists_subsuperset_card_eq
      (show V ∩ D ⊆ D from inter_subset_right)
      ((card_le_card inter_subset_left).trans hV.le) le
    have low : outside B U ≤ outside B V := by
      refine sum_le_sum fun i _ => card_le_card ?_
      intro e he
      obtain ⟨he,hout⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨he,fun hv => hout (hU (mem_inter.mpr ⟨hv,sub i he⟩))⟩
    exact ⟨U,hD,card,(eq U).mpr ((Nat.pow_le_pow_left low 5).trans_lt lt)⟩
  · rintro ⟨U,_,hU,h⟩ sp
    exact ((eq U).mp h).not_ge (sp U hU)

end RotaHighGirth
