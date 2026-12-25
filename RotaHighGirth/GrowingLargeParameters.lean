module

public import RotaHighGirth.GrowingGroupsRisk

/-!
# Simultaneous parameters for the large-spread case

With spread parameter 1000h, round the ratio n/h upwards once. This
controls the number of auxiliary colours, the joint omission demand and
the size of each request group. A separate integer 24th root controls
the demand cutoff used in the group assignment.
-/

@[expose] public section
namespace RotaHighGirth.Growing

/-- All numerical tests for request extension, reservations, heavy
balancing and the subsequent choice of a third column. -/
structure LargeParameters (n k h q b l w G U M : ℕ) : Prop where
  pk : 1 ≤ k
  kh : k ≤ h
  square : k*k ≤ h
  quadratic : 100*k*n ≤ h*h
  gap : 1000*(k+1) ≤ h
  big : 2560000 ≤ h
  cube : n^2 ≤ h^3
  narrow : 1000*h ≤ n
  colours : 5*n ≤ q*h
  few : q ≤ n
  cutoff : b ≤ 10*h
  slots : q*q*(l+2*b) < h
  small : M ≤ h
  groups : G*96 ≤ 49*h
  pos : 0 < G
  space : 4*n ≤ G*U
  conflict : 4*k^2 ≤ G
  risk : n^2*G*(2*M)^96 < G^96
  room : 2*(U*(k+k*n/(M+1))) ≤ M+1
  load : U*(k+k*n/(M+1)) ≤ 50*h
  many : 1000*k ≤ w
  wide : 1000*n ≤ w*h
  joint : k*n ≤ l*h
  loss : w*(q*q*(l+2*b)) ≤ 100*k*n
  popular : k*n ≤ b*h

variable {n k h r A : ℕ}

private theorem squareScale (pk : 1 ≤ k) (slow : k^5 ≤ n) (pn : 0 < n)
    (narrow : h ≤ n) (spread : 10^24*k*n^3 ≤ h^4) :
    10^24*k*n ≤ h*h ∧ 10^12*(k*k) ≤ h ∧ n^2 ≤ h^3 := by
  have first : 10^24*k*n ≤ h*h := by
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pn 2)
    calc
      _ = 10^24*k*n^3 := by ring
      _ ≤ h^4 := spread
      _ = h*h*h^2 := by ring
      _ ≤ h*h*n^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left narrow 2)
  have small : k^4 ≤ k*n :=
    ((Nat.pow_le_pow_right pk (by decide : 4 ≤ 5)).trans slow).trans
      (Nat.le_mul_of_pos_left n pk)
  have minor : n^3 ≤ h^4 := (Nat.le_mul_of_pos_left _ (show 0 < 10^24*k by positivity)).trans spread
  refine ⟨first,?_,?_⟩
  · apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
    calc
      _ = 10^24*k^4 := by ring
      _ ≤ 10^24*(k*n) := Nat.mul_le_mul_left _ small
      _ = 10^24*k*n := by ring
      _ ≤ h*h := first
      _ = _ := by ring
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    _ = n^8 := by ring
    _ ≤ n^9 := Nat.pow_le_pow_right pn (by decide)
    _ = (n^3)^3 := by ring
    _ ≤ (h^4)^3 := Nat.pow_le_pow_left minor 3
    _ = _ := by ring

private theorem rounding (pn : 0 < n) (slow : k^5 ≤ n) (pk : 1 ≤ k) :
    ∃ r : ℕ, 0 < r ∧ n ≤ r^24 ∧ k*r^8 ≤ 256*n := by
  have existsRoot : ∃ x : ℕ, n ≤ x^24 := ⟨n,Nat.le_self_pow (by decide) _⟩
  let r := Nat.find existsRoot
  have high : n ≤ r^24 := Nat.find_spec existsRoot
  have pos : 0 < r := by
    by_contra! bad
    have eq : r = 0 := by omega
    rw [eq,Nat.zero_pow (by decide)] at high
    omega
  have bound : r^24 ≤ 2^24*n := by
    by_cases two : 2 ≤ r
    · have low : (r-1)^24 < n := lt_of_not_ge (Nat.find_min existsRoot (show r-1 < r by omega))
      calc
        _ ≤ (2*(r-1))^24 := Nat.pow_le_pow_left (by omega) 24
        _ = 2^24*(r-1)^24 := mul_pow ..
        _ ≤ _ := Nat.mul_le_mul_left _ low.le
    have eq : r = 1 := by omega
    rw [eq,one_pow]
    exact Nat.mul_pos (by decide) pn
  have kc : k^3 ≤ n := (Nat.pow_le_pow_right pk (by decide : 3 ≤ 5)).trans slow
  refine ⟨r,pos,high,?_⟩
  apply (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
  calc
    _ = k^3*r^24 := by ring
    _ ≤ n*(2^24*n) := Nat.mul_le_mul kc bound
    _ = 256^3*n^2 := by ring
    _ ≤ 256^3*n^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pn (by decide))
    _ = _ := by ring

private theorem roomScale (spread : 10^24*k*n^3 ≤ h^4) (root : k*r^8 ≤ 256*n) :
    1000*k*n^2*r^2 ≤ h^3 := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  calc
    _ = 1000^4*k^3*n^8*(k*r^8) := by ring
    _ ≤ 1000^4*k^3*n^8*(256*n) := Nat.mul_le_mul_left _ root
    _ = (1000^4*256)*(k^3*n^9) := by ring
    _ ≤ (10^24)^3*(k^3*n^9) := Nat.mul_le_mul_right _ (by decide)
    _ = (10^24*k*n^3)^3 := by ring
    _ ≤ (h^4)^3 := Nat.pow_le_pow_left spread 3
    _ = _ := by ring

private theorem groupRoom (ph : 0 < h) (pr : 0 < r) (narrow : h+1 ≤ n)
    (ratio : A*h ≤ 2*n) (scale : 1000*k*n^2*r^2 ≤ h^3) :
    2*(24*A*(k+k*n/(h/r+1))) ≤ h/r+1 := by
  let d := h/r+1
  have pd : 0 < d := Nat.succ_pos _
  have dn : d ≤ n := (Nat.add_le_add_right (Nat.div_le_self h r) 1).trans narrow
  have make : h ≤ r*d := (Nat.lt_mul_div_succ h pr).le
  have fit : 96*A*k*n ≤ d*d := by
    apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos ph (pow_pos pr 2))
    calc
      _ = (A*h)*(96*k*n*r^2) := by ring
      _ ≤ (2*n)*(96*k*n*r^2) := Nat.mul_le_mul_right _ ratio
      _ = 192*(k*n^2*r^2) := by ring
      _ ≤ 1000*(k*n^2*r^2) := Nat.mul_le_mul_right _ (by decide)
      _ = 1000*k*n^2*r^2 := by ring
      _ ≤ h^3 := scale
      _ = h*h^2 := by ring
      _ ≤ h*(r*d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left make 2)
      _ = _ := by ring
  have fits : (k+k*n/d)*d ≤ k*n + k*n := by
    rw [Nat.add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ dn) (Nat.div_mul_le_self ..)
  apply Nat.le_of_mul_le_mul_right _ pd
  change 2*(24*A*(k+k*n/d))*d ≤ d*d
  calc
    _ = 2*(24*A)*((k+k*n/d)*d) := by ring
    _ ≤ 2*(24*A)*(k*n+k*n) := Nat.mul_le_mul_left _ fits
    _ = 96*A*k*n := by ring
    _ ≤ _ := fit

private theorem reservationScale (ph : 0 < h) (ratio : A*h ≤ 2*n)
    (spread : 10^24*k*n^3 ≤ h^4) :
    20*(5*A*(5*A)*(k*A+2*(k*A))) ≤ h := by
  apply Nat.le_of_mul_le_mul_right _ (pow_pos ph 3)
  calc
    _ = 1500*k*(A*h)^3 := by ring
    _ ≤ 1500*k*(2*n)^3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ratio 3)
    _ = 12000*(k*n^3) := by ring
    _ ≤ 10^24*(k*n^3) := Nat.mul_le_mul_right _ (by decide)
    _ = 10^24*k*n^3 := by ring
    _ ≤ h^4 := spread
    _ = _ := by ring

private theorem reserveLoss (ratio : A*h ≤ 2*n) {s : ℕ} (slots : 20*s ≤ h) :
    1000*k*A*s ≤ 100*k*n := by
  calc
    _ = 50*k*A*(20*s) := by ring
    _ ≤ 50*k*A*h := Nat.mul_le_mul_left _ slots
    _ = 50*k*(A*h) := by ring
    _ ≤ 50*k*(2*n) := Nat.mul_le_mul_left _ ratio
    _ = _ := by ring

/-- Choose all numerical witnesses for spread at least 1000h. -/
theorem largeParameters (pk : 1 ≤ k) (slow : k^5 ≤ n) (large : 10^100 ≤ n)
    (narrow : 1000*h ≤ n) (spread : 10^24*k*n^3 ≤ h^4) :
    ∃ q b l w G U M : ℕ, LargeParameters n k h q b l w G U M := by
  have pn : 0 < n := (show 0 < 10^100 by decide).trans_le large
  obtain ⟨quad,sq,cube⟩ := squareScale pk slow pn (by omega) spread
  have ks : k ≤ k*k := Nat.le_mul_of_pos_left _ pk
  have ph : 0 < h := by omega
  obtain ⟨r,pr,high,root⟩ := rounding pn slow pk
  let G := h/4
  let A := n/h+1
  have pa : 0 < A := Nat.succ_pos _
  have low : n ≤ A*h := by
    rw [Nat.mul_comm]
    exact (Nat.lt_mul_div_succ n ph).le
  have ratio : A*h ≤ 2*n := by
    unfold A
    rw [Nat.add_mul,one_mul]
    have := Nat.div_mul_le_self n h
    omega
  have fg : h ≤ 5*G := by unfold G; omega
  have pos : 0 < G := by omega
  have slots := reservationScale ph ratio spread
  have room := groupRoom ph pr (by omega) ratio (roomScale spread root)
  have size : h/r ≤ h := Nat.div_le_self ..
  have marks : (h/r)^24*n ≤ h^24 := by
    calc
      _ ≤ (h/r)^24*r^24 := Nat.mul_le_mul_left _ high
      _ = (h/r*r)^24 := (mul_pow ..).symm
      _ ≤ _ := Nat.pow_le_pow_left (Nat.div_mul_le_self ..) 24
  have risk := Request.groupRiskOfScale pos (by show G ≤ n; unfold G; omega)
    marks (by show 2*h ≤ 10*G; omega) (lt_of_lt_of_le (by decide : 10^96 < 10^100) large)
  have small : k*A ≤ h := by
    have le : k*A+2*(k*A) ≤ 5*A*(5*A)*(k*A+2*(k*A)) :=
      Nat.le_mul_of_pos_left _ (by positivity)
    omega
  have enough : k*n ≤ k*A*h := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ low
  refine ⟨5*A,k*A,k*A,1000*k*A,G,24*A,h/r,?_,?_,?_,?_,?_,?_,cube,narrow,
    ?_,?_,?_,?_,size,?_,pos,?_,?_,risk,room,?_,?_,?_,enough,reserveLoss ratio slots,enough⟩
  · exact pk
  · omega
  · omega
  · exact (Nat.mul_le_mul_right n (Nat.mul_le_mul_right k (by decide : 100 ≤ 10^24))).trans quad
  · omega
  · omega
  · rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ low
  · apply Nat.le_of_mul_le_mul_right _ ph
    calc
      _ = 5*(A*h) := by ring
      _ ≤ 5*(2*n) := Nat.mul_le_mul_left _ ratio
      _ = n*10 := by ring
      _ ≤ _ := Nat.mul_le_mul_left n (by omega)
  · omega
  · omega
  · unfold G
    omega
  · calc
      _ ≤ 4*(A*h) := Nat.mul_le_mul_left _ low
      _ ≤ 4*(A*(5*G)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ fg)
      _ = G*(20*A) := by ring
      _ ≤ G*(24*A) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by decide))
  · rw [pow_two]
    omega
  · omega
  · exact Nat.le_mul_of_pos_right _ pa
  rw [Nat.mul_assoc 1000 k A,Nat.mul_assoc 1000]
  exact Nat.mul_le_mul_left _ ((Nat.le_mul_of_pos_left _ pk).trans enough)

end RotaHighGirth.Growing
