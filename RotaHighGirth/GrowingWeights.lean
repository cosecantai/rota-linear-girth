module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

/-!
# A weighted criterion for simultaneous test success

The weight halves for each extra success. At stationarity, the contribution
of one failed test exceeds the entire possible negative contribution from
tests with many successes.
-/

@[expose] public section
namespace RotaHighGirth.Growing
open Finset

/-- Potential assigned to a test of size z with g successes. -/
noncomputable def weight (q z g : ℕ) : ℝ := (2:ℝ)^(2*q*z) / 2^g

theorem weight_nonneg (q z g : ℕ) : 0 ≤ weight q z g := by
  unfold weight
  positivity

theorem weight_drop {q z g g' : ℕ} (h : g+1 ≤ g') :
    2 * weight q z g' ≤ weight q z g := by
  unfold weight
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have cmp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h
  rw [pow_succ] at cmp
  linarith only [mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ 2^(2*q*z) by positivity)]

theorem weight_rise {q z g g' : ℕ} (h : g ≤ g'+2) :
    weight q z g' ≤ 4 * weight q z g := by
  unfold weight
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  have cmp := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 by norm_num) h
  rw [pow_add] at cmp
  linarith only [mul_le_mul_of_nonneg_left cmp (show (0:ℝ) ≤ 2^(2*q*z) by positivity)]

/-- Above three times the target a test has very small weight. -/
private theorem light {q z g : ℕ} (h : 3*q*z ≤ g) :
    weight q z g ≤ 1/(2:ℝ)^(q*z) := by
  unfold weight
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by rw [mul_assoc] at h ⊢; omega)

/-- The contribution of each test is nonnegative after adding a reserve
whose total over all tests is at most fourteen. -/
private theorem covered {s g : ℕ} (q z : ℕ) (hg : g ≤ s) :
    0 ≤ (100*(q:ℝ)*z - 14*g)*weight q z g + 14*(1/(2:ℝ)^(q*z)*s) := by
  have tail : 0 ≤ 1/(2:ℝ)^(q*z) := by positivity
  rcases le_total g (3*q*z) with small | large
  · have sg : (g:ℝ) ≤ 3*q*z := by exact_mod_cast small
    have hcoeff : 0 ≤ 100*(q:ℝ)*z - 14*g :=
      by linarith only [sg, Nat.cast_nonneg g (α := ℝ)]
    exact add_nonneg (mul_nonneg hcoeff (weight_nonneg ..)) (by positivity)
  have sg : (g:ℝ) ≤ s := by exact_mod_cast hg
  linarith only [mul_nonneg (show (0:ℝ) ≤ 100*q*z by positivity) (weight_nonneg q z g),
    mul_le_mul_of_nonneg_left (light large) (Nat.cast_nonneg g),
    mul_le_mul_of_nonneg_right sg tail]

/-- A stationary permutation meets every target, provided the total
reserve divided by fourteen is at most one. -/
theorem stationary {T : Type*} [Fintype T] {q s : ℕ} {z g : T → ℕ}
    (hq : 1 ≤ q) (hs : 1 ≤ s) (hz : ∀ t, 1 ≤ z t) (hg : ∀ t, g t ≤ s)
    (sum : (∑ t, 1/(2:ℝ)^(q*z t))*s ≤ 1)
    (opt : (∑ t, (100*(q:ℝ)*z t - 14*g t)*weight q (z t) (g t)) ≤ 0) :
    ∀ t, q*z t ≤ g t := by
  intro t
  by_contra! bad
  have tgt : 1 ≤ (q:ℝ)*z t := by exact_mod_cast Nat.mul_pos hq (hz t)
  have missed : (g t:ℝ) < (q:ℝ)*z t := by exact_mod_cast bad
  have coeff : 86 ≤ 100*(q:ℝ)*z t - 14*g t := by linarith only [tgt, missed]
  have heavy : 1 ≤ weight q (z t) (g t) := by
    unfold weight
    rw [one_le_div (by positivity)]
    exact pow_le_pow_right₀ (by norm_num) (by rw [mul_assoc]; omega)
  have total := single_le_sum (s := univ) (fun j _ => covered q (z j) (hg j)) (mem_univ t)
  rw [sum_add_distrib, ← mul_sum, ← sum_mul] at total
  have reserve : 0 ≤ 14*(1/(2:ℝ)^(q*z t)*s) := by
    have : 1 ≤ (s:ℝ) := by exact_mod_cast hs
    positivity
  linarith only [total, reserve, sum, opt, heavy,
    mul_le_mul_of_nonneg_right coeff (weight_nonneg q (z t) (g t))]

/-- An elementary bound for the generating function of the subset weights. -/
private theorem smallPower {x : ℝ} (hx : 0 ≤ x) (n : ℕ) (small : 2*n*x ≤ 1) :
    (1+x)^n ≤ 1+2*n*x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ] at small ⊢
    have prev : 2*n*x ≤ 1 := by linarith only [small,hx]
    rw [pow_succ]
    linarith only [mul_le_mul_of_nonneg_right (ih prev) (add_nonneg zero_le_one hx),
      mul_le_mul_of_nonneg_right prev hx]

/-- It suffices to use a single bound for the entire family of nonempty
subsets. No restriction on the maximum test size is needed. -/
theorem subsetWeightSum {E : Type*} {U : Finset E} {A : Finset (Finset E)} {s q : ℕ}
    (small : 2*U.card*s ≤ 2^q) (sub : ∀ Z ∈ A, Z ⊆ U)
    (nonempty : ∀ Z ∈ A, Z.Nonempty) :
    (∑ Z ∈ A, 1/(2:ℝ)^(q*Z.card))*s ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp
  let x := 1/(2:ℝ)^q
  have hx : 0 ≤ x := by unfold x; positivity
  have cost : 2*U.card*x*s ≤ 1 := by
    unfold x
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity), mul_one, one_mul]
    exact_mod_cast small
  have cap : 2*U.card*x ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) (by exact_mod_cast hs : 1 ≤ (s:ℝ))).trans cost
  have e : ∅ ∉ A := fun h => (nonempty ∅ h).ne_empty rfl
  have inc : insert ∅ A ⊆ U.powerset := by
    intro Z hZ
    rw [mem_powerset]
    rcases mem_insert.mp hZ with rfl|h
    · exact empty_subset _
    exact sub Z h
  have bound := prod_one_add (f := fun _ => x) U
  simp only [prod_const] at bound
  have total := sum_le_sum_of_subset_of_nonneg (f := fun Z => x^Z.card) inc
    (fun _ _ _ => by positivity)
  rw [sum_insert e, card_empty, pow_zero, ← bound] at total
  have main : (∑ Z ∈ A, x^Z.card) ≤ 2*U.card*x :=
    by linarith only [total, smallPower hx U.card cap]
  have result := (mul_le_mul_of_nonneg_right main (Nat.cast_nonneg s)).trans cost
  simpa only [x, div_pow, one_pow, ← pow_mul] using result

/-- Subtype form for direct use with the finite-test stationary criterion. -/
theorem subsetWeightSumType {E : Type*} {U : Finset E} {A : Finset (Finset E)} {s q : ℕ}
    (small : 2*U.card*s ≤ 2^q) (sub : ∀ Z ∈ A, Z ⊆ U)
    (nonempty : ∀ Z ∈ A, Z.Nonempty) :
    (∑ Z : A, 1/(2:ℝ)^(q*Z.val.card))*s ≤ 1 := by
  have result := subsetWeightSum small sub nonempty
  rw [sum_subtype A (p := fun Z => Z ∈ A) (fun _ => Iff.rfl)] at result
  exact result

end RotaHighGirth.Growing
