module
public import RotaHighGirth.LossInitialSupply
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Uniform numerical estimates for the initial supply and clearance.
The coarse threshold here is only used to certify eventual validity. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

open Real
variable {a : ℝ} {b s : ℕ}

def block (a : ℝ) := ⌊a/1000⌋₊

structure Bounds (n k : ℕ) (a : ℝ) (b : ℕ) : Prop where
  large : 100 ≤ n
  log : 1 ≤ Real.log n
  big : Real.log n ≤ a
  small : 10000*a ≤ n
  cost : 500*((k:ℝ)+b) ≤ a
  supply : n*Real.log n ≤ 10*a*b

theorem logMass (hn : 0 < n) (big : (10:ℝ)^20 ≤ Real.log n) :
    10^18 * Real.log n ≤ (n:ℝ) := by
  let z := Real.log n
  have high : 10^20 ≤ z := big
  have low : 0 ≤ z := by linarith
  have e : exp (z/2)^2 = n := by
    rw [sq,← exp_add,add_halves,Real.exp_log (by positivity)]
  have bound := pow_le_pow_left₀ (by linarith : 0 ≤ z/2+1) (Real.add_one_le_exp _) 2
  rw [e] at bound
  change 10^18*z ≤ (n:ℝ)
  nlinarith [mul_le_mul_of_nonneg_right high low]

theorem scaleMass (pos : 1 ≤ k) (large : 10^6*k^2 ≤ n)
    (big : (10:ℝ)^20 ≤ Real.log n) :
    2000*(n:ℝ)*Real.log n ≤ scale n k ^ 2 := by
  have np : 0 < n := by nlinarith
  have l : (10:ℝ)^6*(k:ℝ)^2 ≤ n := by exact_mod_cast large
  have lz : 0 ≤ Real.log n := by linarith
  have kp : (0:ℝ) < k := by positivity
  unfold scale tau
  rcases le_total 1 (Real.log n / k) with e | e
  · rw [min_eq_left e]
    field_simp
    linarith [logMass np big,mul_nonneg (Nat.cast_nonneg n) lz]
  rw [min_eq_right e]
  field_simp
  linarith [mul_le_mul_of_nonneg_left big (Nat.cast_nonneg n),sq_nonneg (k:ℝ)]

theorem parameters (pos : 1 ≤ k) (large : 10^6*k^2 ≤ n)
    (big : (10:ℝ)^20 ≤ Real.log n) :
    Bounds n k (scale n k) (block (scale n k)) := by
  have np : 0 < n := by nlinarith
  obtain ⟨ht,tiny,_,_⟩ := threshold pos large
  have mass := scaleMass pos large big
  have hn := logMass np big
  let a := scale n k
  have hp : 0 < a := by unfold a scale; positivity
  have h1 : 1 ≤ Real.log n := by linarith
  have ln : Real.log n ≤ n := by linarith
  have high : Real.log n ≤ a := by
    change 2000*(n:ℝ)*Real.log n ≤ a^2 at mass
    nlinarith [mul_le_mul_of_nonneg_right ln (show 0 ≤ Real.log n by linarith)]
  have small : 10000*a ≤ n := by
    unfold a scale
    linarith [mul_le_mul_of_nonneg_right tiny (Nat.cast_nonneg n),Nat.cast_nonneg (α:=ℝ) n]
  have l : (10:ℝ)^6*(k:ℝ)^2 ≤ n := by exact_mod_cast large
  have cost : 1000*(k:ℝ) ≤ a := by
    change 2000*(n:ℝ)*Real.log n ≤ a^2 at mass
    nlinarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg n)]
  have low : a/2000 ≤ block a := by
    unfold block
    linarith [Nat.lt_floor_add_one (a/1000)]
  have up : (block a:ℝ) ≤ a/1000 := Nat.floor_le (by positivity)
  refine ⟨by nlinarith,h1,high,small,?_,?_⟩
  · change 500*((k:ℝ)+block a) ≤ a
    linarith
  change (n:ℝ)*Real.log n ≤ 10*a*block a
  change 2000*(n:ℝ)*Real.log n ≤ a^2 at mass
  linarith [mul_le_mul_of_nonneg_left low hp.le, sq_nonneg a]

theorem Bounds.risk (h : Bounds n k a b) (z : ℝ) (sz : z ≤ (n:ℝ)^2) :
    z*((n:ℝ)^2*exp (-900*a)) +
      (2^n*((n:ℝ)*n+1)^n)*exp (-35000*a*b) < 1 := by
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by have := h.large; omega)
  have e := Real.exp_log np
  have half : exp (-1) < 1/2 := by
    rw [exp_neg,inv_lt_iff_one_lt_mul₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have first : z*((n:ℝ)^2*exp (-900*a)) < 1/2 := by
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_right sz (by positivity)) _
    rw [← mul_assoc,← pow_add,← show exp ((↑(2+2:ℕ):ℝ)*Real.log n) = (n:ℝ)^(2+2:ℕ)
      by rw [exp_nat_mul,e],← exp_add]
    norm_num
    exact lt_of_le_of_lt (exp_le_exp.mpr (by linarith [h.log,h.big])) half
  have three : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by have := h.large; omega)
  have base : 2*((n:ℝ)*n+1) ≤ exp (3*Real.log n) := by
    rw [show (3:ℝ) = ↑(3:ℕ) by norm_num,exp_nat_mul,e]
    nlinarith [mul_le_mul_of_nonneg_right three (sq_nonneg (n:ℝ))]
  have second : (2^n*((n:ℝ)*n+1)^n)*exp (-35000*a*b) < 1/2 := by
    rw [← mul_pow]
    apply lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) base n) (exp_pos _).le) _
    rw [← exp_nat_mul,← exp_add]
    exact lt_of_le_of_lt (exp_le_exp.mpr (by linarith [h.supply,mul_le_mul_of_nonneg_left h.log np.le])) half
  linarith

end RotaHighGirth.Growing.Loss
