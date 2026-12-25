module
public import RotaHighGirth.ETest

@[expose] public section
namespace RotaHighGirth.Growing.ESpread

private theorem roundQuarter {H n p : ℕ} (large : 2560000 ≤ H) (nn : H^200 ≤ n)
    (small : p+1 ≤ 200) : n ≤ H^(p+1)*((n/H^p)/4) := by
  have hp : 0 < H := by omega
  have bound : H^p*4 ≤ n := by
    refine (Nat.mul_le_mul_left _ (by omega : 4 ≤ H)).trans ?_
    rw [← pow_succ]
    exact (Nat.pow_le_pow_right hp small).trans nn
  rw [Nat.div_div_eq_div_mul, pow_succ]
  have pos := Nat.div_pos bound (by positivity)
  have lo := Nat.lt_mul_div_succ n (by positivity : 0 < H^p*4)
  refine lo.le.trans ?_
  rw [mul_assoc,mul_assoc]
  apply Nat.mul_le_mul_left
  exact le_trans (by omega) (Nat.mul_le_mul_right _ (by omega : 8 ≤ H))

theorem tupleRoom {H n b : ℕ} (large : 2560000 ≤ H) (nn : H^200 ≤ n)
    (small : H^100*b ≤ n) :
    let m := n/H^22
    let q := n/H^45
    Room n b (n/H) (n/H^20) (H^50) m q ∧
    (∀ z, H^90*z ≤ n → z ≤ m) ∧ (∀ c, H^100*c ≤ n*n → c ≤ m*q) ∧
    n ≤ H^23*m ∧ n ≤ H^2*((n/H)/4) ∧ n ≤ H^21*((n/H^20)/4) := by
  let m := n/H^22
  let q := n/H^45
  have hp : 0 < H := by omega
  have upper (p : ℕ) (hs : p+1 ≤ 200) : n ≤ H^(p+1)*(n/H^p) :=
    (roundQuarter large nn hs).trans (Nat.mul_le_mul_left _ (Nat.div_le_self _ _))
  have mu : n ≤ H^23*m := upper 22 (by decide)
  have qu : n ≤ H^46*q := upper 45 (by decide)
  have down (i j z : ℕ) (le : i ≤ j) (bound : H^j*z ≤ n) : z ≤ n/H^i := by
    apply (Nat.le_div_iff_mul_le (by positivity)).mpr
    rw [mul_comm]
    exact (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp le)).trans bound
  refine ⟨?_,fun z => down 22 90 z (by decide),?_,mu,?_,roundQuarter large nn (p:=20) (by decide)⟩
  · have qp : 1 ≤ q := Nat.div_pos ((Nat.pow_le_pow_right hp (by decide : 45 ≤ 200)).trans nn)
      (by positivity)
    have bq : b ≤ q := down 45 100 b (by decide) small
    have ratio : H^23*q ≤ m := by
      apply (Nat.le_div_iff_mul_le (by positivity : 0 < H^22)).mpr
      rw [mul_right_comm,← pow_add]
      exact Nat.mul_div_le n (H^45)
    have wide := (Nat.mul_le_mul_right q ((by omega : 1000 ≤ H).trans
      (Nat.le_self_pow (by decide : 23 ≠ 0) H))).trans ratio
    have few : q*n ≤ m*m := by
      refine (Nat.mul_le_mul_left q mu).trans ?_
      rw [← mul_assoc,mul_comm q]
      exact Nat.mul_le_mul_right _ ratio
    have spare : 100*m ≤ n/H^20 := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [mul_right_comm]
      refine (Nat.mul_le_mul_right _ (show 100*H^20 ≤ H^22 from ?_)).trans (Nat.mul_div_le n _)
      rw [show 22 = 2+20 by decide,pow_add]
      exact Nat.mul_le_mul_right _ ((by omega : 100 ≤ H).trans (Nat.le_self_pow (by decide) _))
    have scale : n/H^20 ≤ n/H := Nat.div_le_div_left (Nat.le_self_pow (by decide) H) hp
    refine ⟨by omega,bq,by omega,few,spare,scale,Nat.div_le_self _ _,
      qu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))),by omega,?_⟩
    calc
      _ ≤ n*(5*q) := Nat.mul_le_mul_left _ (by omega)
      _ = 5*(q*n) := by ring
      _ ≤ 5*(m*m) := Nat.mul_le_mul_left _ few
      _ = 5*m*m := by rw [mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  · intro c bound
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < H^69)
    calc
      _ ≤ H^100*c := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp (by decide))
      _ ≤ n*n := bound
      _ ≤ (H^23*m)*(H^46*q) := Nat.mul_le_mul mu qu
      _ = _ := by rw [mul_mul_mul_comm,← pow_add]
  · simpa only [pow_one] using roundQuarter large nn (p:=1) (by decide)

end RotaHighGirth.Growing.ESpread
