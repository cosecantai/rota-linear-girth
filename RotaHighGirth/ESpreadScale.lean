module
public import RotaHighGirth.ESpreadBuild

/-! Explicit positive densities in the simultaneous initial array. -/

@[expose] public section
namespace RotaHighGirth.Growing.ESpread
open Finset Request

variable {n H : ℕ}

private theorem scales (large : 2560000 ≤ H) (rank : H^100 ≤ n)
    (types : (H^10)^(H^15) ≤ n) :
    ∃ r, Scales n (n/H) (n/H^3) (H^2) (n/H^20) (H^15) (H^5) (H^10) r := by
  have H1 : 1 < H := by omega
  have H0 : 0 < H := by omega
  have hd (i j : ℕ) (h : i ≤ j) : H^i ≤ H^j := pow_le_pow_right₀ H1.le h
  have below (i : ℕ) (h : i ≤ 100) : H^i ≤ n := (hd i 100 h).trans rank
  have hn : 0 < n := lt_of_lt_of_le (by positivity) rank
  let h := n/H
  let b := n/H^3
  let l := n/H^20
  have hL : n ≤ 2*H*h := by
    have hp : 1 ≤ h := Nat.le_div_iff_mul_le H0 |>.mpr (by simpa using below 1 (by decide))
    have ht : n < H*(h+1) := Nat.lt_mul_div_succ n H0
    linarith only [ht,Nat.mul_le_mul_left H hp]
  have bL : n ≤ 2*H^3*b := by
    have bp : 1 ≤ b := Nat.le_div_iff_mul_le (by positivity : 0<H^3) |>.mpr
      (by simpa using below 3 (by decide))
    have bt : n < H^3*(b+1) := Nat.lt_mul_div_succ n (by positivity)
    linarith only [bt,Nat.mul_le_mul_left (H^3) bp]
  have bU : H^3*b ≤ n := Nat.mul_div_le _ _
  have lU : H^20*l ≤ n := Nat.mul_div_le _ _
  have hh : 2560000 ≤ h := by
    apply (Nat.le_div_iff_mul_le H0).mpr
    apply le_trans _ (below 2 (by decide))
    rw [pow_two]
    exact Nat.mul_le_mul_right _ large
  have cube : n^2 ≤ h^3 := by
    have bound : 8*H^3 ≤ n := by
      apply le_trans _ (below 4 (by decide))
      rw [show H^4=H*H^3 by ring]
      exact Nat.mul_le_mul_right _ (by omega)
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 8*H^3 by positivity)
    linarith only [Nat.mul_le_mul_right (n^2) bound,Nat.pow_le_pow_left hL 3]
  have bh : 4*b*n ≤ h^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*H^2 by positivity)
    have z := Nat.mul_le_mul_right (H^2*b) (by omega : 16 ≤ H)
    have t : 16*H^2*b ≤ n := by linarith only [z,bU]
    linarith only [Nat.mul_le_mul_right n t,Nat.pow_le_pow_left hL 2]
  have hb : b < h := by
    have z := Nat.mul_le_mul_right (H*b) (by omega : 4 ≤ H)
    have w := Nat.mul_le_mul_right b (hd 2 3 (by decide))
    have : 2*b ≤ h := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*H by positivity)
      linarith only [z,w,bU,hL]
    omega
  have big : 256*n^3 < b^4 := by
    have bound : 4096*H^12 < n := by
      apply lt_of_lt_of_le _ (below 13 (by decide))
      rw [show H^13=H*H^12 by ring]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (16*H^12))
    linarith only [Nat.mul_lt_mul_of_pos_right bound (by positivity : 0<n^3),Nat.pow_le_pow_left bL 4]
  have hq : 5*n ≤ H^2*h := by
    linarith only [hL,Nat.mul_le_mul_right (H*h) (by omega : 10 ≤ H)]
  have active : H^5*(2*n) ≤ H^10*b := by
    linarith only [Nat.mul_le_mul_left (H^5) bL,
      Nat.mul_le_mul_right (H^8*b) (by omega : 4 ≤ H),
      Nat.mul_le_mul_right b (hd 9 10 (by decide))]
  let r := (n-H^6*l)/H^20
  have left : H^6*l ≤ n := (Nat.mul_le_mul_right l (hd 6 20 (by decide))).trans lU
  have rU : H^20*r ≤ n-H^6*l := Nat.mul_div_le _ _
  have cover : n-H^6*l < H^20*(r+1) := Nat.lt_mul_div_succ _ (by positivity)
  have rl : r ≤ l := Nat.div_le_div_right (Nat.sub_le _ _)
  have cap : H^6*l + 2*(H^15*r) < b := by
    have t : 8*H^15*l ≤ b := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*H^3 by positivity)
      linarith only [bL,lU,Nat.mul_le_mul_right (H^18*l) (by omega : 16 ≤ H),
        Nat.mul_le_mul_right l (hd 19 20 (by decide))]
    have bp : 0 < b := by by_contra! z; rw [show b=0 by omega] at big; simp at big
    linarith only [bp,t,Nat.mul_le_mul_right l (hd 6 15 (by decide)),Nat.mul_le_mul_left (H^15) rl]
  have wide : 4*(n-H^20*r) ≤ h := by
    have one : 8*H^20 ≤ h := by
      apply (Nat.le_div_iff_mul_le H0).mpr
      linarith only [Nat.mul_le_mul_right (H^21) (by omega : 8 ≤ H),below 22 (by decide)]
    have two : 8*(H^6*l) ≤ h := by
      apply (Nat.le_div_iff_mul_le H0).mpr
      linarith only [Nat.mul_le_mul_right (H^7*l) (by omega : 8 ≤ H),
        Nat.mul_le_mul_right l (hd 8 20 (by decide)),lU]
    rw [mul_add,mul_one] at cover
    omega
  have pr : 0 < r := by
    have le : h ≤ n := Nat.div_le_self _ _
    by_contra z
    rw [Nat.eq_zero_of_not_pos z,mul_zero,Nat.sub_zero] at wide
    omega
  have rate : 16*H^10*n*l ≤ h^2 := by
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*H^2 by positivity)
    have low : 64*H^12*l ≤ n := by
      linarith only [lU,Nat.mul_le_mul_right (H^12*l) (by omega : 64 ≤ H),
        Nat.mul_le_mul_right l (hd 13 20 (by decide))]
    linarith only [Nat.mul_le_mul_right n low,Nat.pow_le_pow_left hL 2]
  have pp : 2 ≤ H^5 := by have := hd 1 5 (by decide); rw [pow_one] at this;omega
  have space : H^20*r + H^6*l ≤ n := by omega
  refine ⟨r,hn,hb,hh,cube,hq,below 2 (by decide),bh,big,pr,pp,hd 5 10 (by decide),
    types,active,?_,?_,?_,(Nat.mul_le_mul_left _ rl).trans rate,?_⟩
  · change H^2*H^2*l*H^2 + 2*(H^15*r) < b
    linarith only [cap]
  · change H^15*(H^5*r)+H^2*H^2*l*H^2 ≤ n
    linarith only [space]
  · rw [show H^15*(H^5*r)=H^20*r by ring]
    exact wide
  change 8*H^10*l*n ≤ h^2
  linarith only [rate,Nat.zero_le (H^10*l*n)]

theorem initial {E : Type*} [DecidableEq E] {B : Fin n → Finset E}
    (size : ∀ i, (B i).card = n) (spread : SpreadRows B (20*(n/H)))
    (large : 2560000 ≤ H) (rank : H^100 ≤ n) (types : (H^10)^(H^15) ≤ n) :
    ∃ G, Initial B G (n/H) (n/H^20) (n/H) (n/H^20) := by
  obtain ⟨_,s⟩ := scales large rank types
  exact build size spread s

end RotaHighGirth.Growing.ESpread
