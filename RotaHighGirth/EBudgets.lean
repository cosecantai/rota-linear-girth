module
public import RotaHighGirth.EInstallSpec

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
variable {n H k : ℕ}

theorem sixthPower (m : ℕ) (lo : 64 ≤ m) : m^6 ≤ 2^m := by
  induction m,lo using Nat.le_induction with
  | base => decide
  | succ m lo ih =>
    have t := Nat.pow_le_pow_left (show 64*(m+1) ≤ 65*m by omega) 6
    rw [mul_pow,mul_pow] at t
    rw [pow_succ 2]
    omega

theorem exponential (large : 2560000 ≤ H) (nn : H^1000 ≤ n) :
    16*n^3 < 2^(n/H/2) := by
  let m := n/H/2
  have h : 0 < H := by omega
  have lm : 16*H ≤ m := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    apply (Nat.le_div_iff_mul_le h).mpr
    calc
      _ = 32*H^2 := by ring
      _ ≤ H*H^2 := Nat.mul_le_mul_right _ (by omega)
      _ = H^3 := by ring
      _ ≤ H^1000 := Nat.pow_le_pow_right h (by decide)
      _ ≤ n := nn
  have mp : 0 < m := by omega
  have eq : m = n/(H*2) := (Nat.div_div_eq_div_mul n H 2)
  have low := Nat.lt_mul_div_succ n (show 0 < H*2 by omega)
  rw [← eq] at low
  have bound : n < 4*H*m := by
    apply low.trans_le
    have := Nat.mul_le_mul_left (H*2) (show m+1 ≤ 2*m by omega)
    linarith
  have sm := Nat.pow_le_pow_left lm 3
  rw [mul_pow] at sm
  calc
    _ < 16*(4*H*m)^3 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left bound (by decide)) (by decide)
    _ = 1024*H^3*m^3 := by ring
    _ ≤ m^3*m^3 := Nat.mul_le_mul_right _ (by omega)
    _ = m^6 := by ring
    _ ≤ _ := sixthPower m (by omega)

theorem budgets (large : 2560000 ≤ H) (kn : H^1000*k ≤ n) :
    (H^2*k)*H^300 ≤ n ∧ H^100*(H^120*k) ≤ n ∧
    H^100*(H^120*k*n) ≤ n^2 ∧
    n*((H^2*k)*H^70) + 1000000*H^100*n*k ≤ H^120*k*n ∧
    10^12*H^100*H^120*k ≤ n ∧ 10^9*H^100*k ≤ H^120*k ∧
    10^6*(H^120+H^100) ≤ H^140 := by
  have hp : 0 < H := by omega
  have pow (a b : ℕ) (h : a ≤ b) := Nat.pow_le_pow_right hp h
  have scale (a : ℕ) (h : a ≤ 1000) := (Nat.mul_le_mul_right k (pow a 1000 h)).trans kn
  have al : H^100*(H^120*k) ≤ n := by
    rw [← mul_assoc,← pow_add]
    exact scale _ (by decide)
  have big := Nat.pow_le_pow_left large 2
  refine ⟨?_,al,?_,?_,?_,?_,?_⟩
  · convert scale 302 (by decide) using 1; ring
  · rw [← mul_assoc,pow_two]
    exact Nat.mul_le_mul_right _ al
  · have t : H^72 + 1000000*H^100 ≤ H^120 := by
      have q := Nat.mul_le_mul_right (H^100) (show 1000001 ≤ H by omega)
      rw [← pow_succ'] at q
      exact le_trans (by have := pow 72 100 (by decide); omega) (q.trans (pow _ 120 (by decide)))
    convert Nat.mul_le_mul_right n (Nat.mul_le_mul_right k t) using 1
    ring
  · apply le_trans _ (scale 222 (by decide))
    apply Nat.mul_le_mul_right
    convert Nat.mul_le_mul_right (H^100*H^120) (show 10^12 ≤ H^2 by omega) using 1 <;> ring
  · apply Nat.mul_le_mul_right
    apply le_trans _ (pow 102 120 (by decide))
    convert Nat.mul_le_mul_right (H^100) (show 10^9 ≤ H^2 by omega) using 1
    ring
  have t := Nat.mul_le_mul_right (H^120) (show 2000000 ≤ H by omega)
  rw [← pow_succ'] at t
  exact le_trans (by have := pow 100 120 (by decide); omega) (t.trans (pow _ 140 (by decide)))

end RotaHighGirth.Growing.ESpread
