module
public import RotaHighGirth.ESpreadRepair

/-! Linear parameters for the Part E short repair. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C t : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E}
  {L : Fin n → Finset (Fin n)} {u v w : Fin n} {Z S : Finset (Fin n)} {x y : E}

variable {U H : ℕ}

private theorem floorLower {a : ℕ} (p : 0 < a) (le : a ≤ n) : n ≤ 2*a*(n/a) := by
  have one : 1 ≤ n/a := (Nat.le_div_iff_mul_le p).mpr (by simpa using le)
  linarith only [Nat.lt_mul_div_succ n p,Nat.mul_le_mul_left a one]

private theorem repairScales (large : 2560000 ≤ H) (nn : H^100 ≤ n)
    (up : 1 ≤ U) (uh : 4*U^2 ≤ H) (supply : 2000*(n/U) ≤ c)
    (cost : H^100 ≤ b) (few : H^100*A ≤ n) (close : H^100*C ≤ n^2) :
    RepairScales n (n/H^40) c (n/H) (n/H^20) (n/U) (n/H^21) (n/H^30)
      (2*H^40) b A C := by
  have H1 : 1 ≤ H := by omega
  have H0 : 0 < H := H1
  have hd (i j : ℕ) (h : i ≤ j) : H^i ≤ H^j := pow_le_pow_right₀ H1 h
  have below (i : ℕ) (h : i ≤ 100) : H^i ≤ n := (hd i 100 h).trans nn
  have hn : 0 < n := lt_of_lt_of_le (by positivity) nn
  have uh' : U ≤ H := by nlinarith
  have hn' : H ≤ n := by simpa using below 1 (by decide)
  have sl := floorLower up (uh'.trans hn')
  have hs : n/H ≤ n/U := Nat.div_le_div_left uh' up
  have jump (i j : ℕ) (ij : i+1 ≤ j) : 10000*(n/H^j) ≤ n/H^i := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < H^i)).mpr
    have z : 10000*H^i ≤ H^j := by
      apply le_trans _ (hd _ _ ij)
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by omega)
    linarith only [Nat.mul_le_mul_right (n/H^j) z,Nat.mul_div_le n (H^j)]
  have z := jump 1 40 (by decide)
  rw [pow_one] at z
  have ap : A ≤ n/H^100 := (Nat.le_div_iff_mul_le (by positivity : 0 < H^100)).mpr
    (by rwa [mul_comm])
  have hk : 0 < n/H^40 := Nat.div_pos (below _ (by decide)) (by positivity)
  have width := floorLower (by positivity : 0 < H^40) (below _ (by decide))
  have wide := jump 30 40 (by decide)
  have scale : 1000*n ≤ (n/H^30)*(n/U) := by
    have w' : 2000*U ≤ n/H^30 := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < H^30)).mpr
      linarith only [Nat.mul_le_mul_right (H^30) uh',Nat.mul_le_mul_right (H^31)
        (by omega : 2000 ≤ H),below 32 (by decide)]
    linarith only [sl,Nat.mul_le_mul_right (n/U) w']
  have rare : n*(n/H) ≤ (n/U)^2 := by
    apply Nat.le_of_mul_le_mul_left _ H0
    linarith only [Nat.mul_le_mul_left n (Nat.mul_div_le n H),Nat.pow_le_pow_left sl 2,
      Nat.mul_le_mul_right ((n/U)^2) uh]
  have small : 2*(n/H) ≤ n := (Nat.mul_le_mul_right _ (by omega : 2 ≤ H)).trans (Nat.mul_div_le _ _)
  have avoid : A + n/H^21 ≤ n/H^20 := by
    have := jump 20 21 (by decide)
    have := jump 20 100 (by decide)
    omega
  have afr : A ≤ n/U := by
    have a := jump 1 100 (by decide)
    rw [pow_one] at a
    omega
  have budget : 22*(2*H^40) ≤ b := by
    linarith only [Nat.mul_le_mul_right (H^40) (by omega : 44 ≤ H),hd 41 100 (by decide),cost]
  have cw : C ≤ n/H^30*n := by
    have z := floorLower (by positivity : 0 < H^30) (below _ (by decide))
    have le : 2*H^30 ≤ H^100 := by
      linarith only [Nat.mul_le_mul_right (H^30) (by omega : 2 ≤ H),hd 31 100 (by decide)]
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2*H^30)
    linarith only [Nat.mul_le_mul_right C le,close,Nat.mul_le_mul_right n z]
  have wd : n/H^30*n ≤ (n/H^21)*(n/U) := by
    have bound : 2*U*(n/H^30) ≤ n/H^21 := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < H^21)).mpr
      have cap : 2*U*H^21 ≤ H^30 := by
        linarith only [Nat.mul_le_mul_right (H^21) uh',Nat.mul_le_mul_right (H^22)
          (by omega : 2 ≤ H),hd 23 30 (by decide)]
      linarith only [Nat.mul_le_mul_right (n/H^30) cap,Nat.mul_div_le n (H^30)]
    linarith only [Nat.mul_le_mul_left (n/H^30) sl,Nat.mul_le_mul_right (n/U) bound]
  have room : 2*(n/H^30)*n+C < (n/H^21)*(300*(n/U)) := by
    linarith only [cw,wd,Nat.mul_pos (Nat.div_pos (below 30 (by decide)) (by positivity)) hn]
  exact ⟨by positivity,hk,hn,by rwa [mul_comm (n/H^40)],by omega,by omega,
    scale,supply,rare,small,avoid,afr,budget,room⟩

theorem shortRepairs [Fintype E] (rk : M.eRank = n)
    (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (spread : Request.SpreadRows B c)
    (ini : Initial B G₀ (n/H) (n/H^20) (n/H) (n/H^20))
    (large : 2560000 ≤ H) (nn : H^100 ≤ n)
    (up : 1 ≤ U) (uh : 4*U^2 ≤ H) (supply : 2000*(n/U) ≤ c)
    (girth : H^100*k ≤ n) (lock : ∀ j, H^100*(L j).card ≤ n)
    (cost : H^100 ≤ b) (few : H^100*A ≤ n) (close : H^100*C ≤ n^2) :
    ShortRepairs M B O L G₀ c b A C := by
  have H0 : 0 < H := by omega
  have le (a) (bound : H^100*a ≤ n) : a ≤ n/H^40 := by
    apply (Nat.le_div_iff_mul_le (by positivity : 0 < H^40)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right a (pow_le_pow_right₀ H0 (by decide : 40 ≤ 100))).trans bound
  have girth' : Girth M n (n/H^40) := by
    intro X hx
    exact le_trans (ENat.natCast_le_natCast.mpr (by have := le k girth; omega)) (hg X hx)
  exact repairConfigured rk rows girth' (fun j => le _ (lock j)) spread ini
    (repairScales large nn up uh supply cost few close)

end RotaHighGirth.Growing.ESpread
