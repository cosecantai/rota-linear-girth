module
public import RotaHighGirth.LossGrowth

/-! An eventual length budget for growth and reshuffling. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

open Real

def rounds (n : ℕ) := ⌊Real.log n / 10^8⌋₊ + 1

theorem thresholdBig (high : exp (2*10^8) ≤ Real.log n) :
    10^20 ≤ Real.log n := by
  have p := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 10^6)
    (by linarith [add_one_le_exp (10^7)] : (10:ℝ)^6 ≤ exp (10^7)) 4
  rw [← exp_nat_mul] at p
  exact le_trans (by norm_num : (10:ℝ)^20 ≤ (10^6)^4)
    (p.trans ((exp_le_exp.mpr (by norm_num)).trans high))

theorem depthSize (pos : 1 ≤ k) (large : 10^6*k^2 ≤ n)
    (big : (10:ℝ)^20 ≤ Real.log n) :
    Real.log n * k ≤ 20000 * (block (scale n k):ℝ) := by
  have h := parameters pos large big
  have kp : (0:ℝ) < k := by positivity
  have np : 0 < n := by nlinarith
  have nlarge : 10^6 * (Real.log n)^2 ≤ n := by
    let z := Real.log n
    have low : 10^20 ≤ z := big
    have m : 0 ≤ z/3 := by linarith
    have l := pow_le_pow_left₀ m ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp (z/3))) 3
    rw [← exp_nat_mul,show (↑(3:ℕ):ℝ)*(z/3) = z by norm_num; ring,
      show exp z = n from Real.exp_log (by positivity)] at l
    change 10^6*z^2 ≤ (n:ℝ)
    linarith [mul_le_mul_of_nonneg_right low (sq_nonneg z),sq_nonneg z]
  have le : Real.log n * k ≤ 10*scale n k := by
    unfold scale tau
    rcases le_total 1 (Real.log n / k) with e | e
    · have z := (le_div_iff₀ kp).mp e
      rw [min_eq_left e]
      linarith [mul_le_mul_of_nonneg_left z (zero_le_one.trans h.log)]
    rw [min_eq_right e]
    field_simp
    have bound : 10^6*(k:ℝ)^2 ≤ n := by exact_mod_cast large
    nlinarith [mul_le_mul_of_nonneg_right bound (zero_le_one.trans h.log)]
  unfold block
  linarith [Nat.lt_floor_add_one (scale n k/1000),h.big,h.log]

theorem eventualScale (pos : 1 ≤ k) (large : 10^6*k^2 ≤ n)
    (high : exp (2*10^8) ≤ Real.log n) :
    Scale n k (block (scale n k)) (rounds n) := by
  let b := block (scale n k)
  let L := rounds n
  let z := Real.log n
  have big : 10^20 ≤ z := thresholdBig high
  have h := parameters pos large big
  have le : z*k ≤ 20000*(b:ℝ) := depthSize pos large big
  have kp : (0:ℝ) < k := by positivity
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast pos
  have lz : 0 ≤ z := by linarith
  have low : z/10^8 < (L:ℝ) := by unfold L rounds; push_cast; exact Nat.lt_floor_add_one _
  have up : (L:ℝ) ≤ z/10^8+1 := by
    unfold L rounds
    push_cast
    exact add_le_add_left (Nat.floor_le (by unfold z at lz; positivity)) _
  refine ⟨pos,large,?_,?_,?_⟩
  · have u : (10000:ℝ)*b ≤ n := by linarith [h.small,h.cost,Nat.cast_nonneg (α:=ℝ) k]
    exact_mod_cast u
  · have p : (1000:ℝ)*k*(L+1:ℝ) ≤ b := by
      linarith [mul_le_mul_of_nonneg_left up kp.le,mul_le_mul_of_nonneg_right big kp.le]
    exact_mod_cast p
  have max : exp (10^8) * (k:ℝ) ≤ b := by
    have hi : 20000*exp (10^8) ≤ z := by
      have e : (20000:ℝ) ≤ exp (10^8) := by linarith [add_one_le_exp (10^8)]
      rw [two_mul,exp_add] at high
      exact (mul_le_mul_of_nonneg_right e (exp_pos _).le).trans high
    linarith [mul_le_mul_of_nonneg_right hi kp.le]
  have e : (n:ℝ) < exp (10^8)^L := by
    rw [← exp_nat_mul,← Real.log_lt_iff_lt_exp (by have := h.large; positivity : (0:ℝ)<n)]
    change z < _
    linarith
  have p : (n:ℝ)*k^L < (b:ℝ)^L := by
    apply (mul_lt_mul_of_pos_right e (pow_pos kp L)).trans_le
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) max L
  exact_mod_cast p

end RotaHighGirth.Growing.Loss
