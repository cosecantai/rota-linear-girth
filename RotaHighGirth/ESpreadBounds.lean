module
public import RotaHighGirth.ESpreadInitial

/-! Numerical compatibility of the exterior-supply parameters. -/

@[expose] public section
namespace RotaHighGirth.Growing.ESpread

theorem exteriorBounds {n H k : ℕ} (nn : H^1000 ≤ n) (large : 10^200 ≤ H)
    (girth : H^1000*k ≤ n) (_hk : 0 < k) :
    let d := n/10^28
    let U : ℕ := 10^70
    let h := n/H
    let b := H^2*k
    let c := 2000*(n/U)
    let P := H^140
    n*k+h*k ≤ h*b ∧ 9*b ≤ n ∧ c*n+n*b+2*(P*n)*k ≤ d*(50*d) ∧
    P*(2*k)+4*k ≤ c ∧ 100*h ≤ c ∧ c ≤ 100*d := by
  let d := n/10^28
  let U : ℕ := 10^70
  let h := n/H
  let b := H^2*k
  let q := n/U
  let c := 2000*q
  let P := H^140
  have H1 : 1 ≤ H := by omega
  have Hn : H ≤ n := by
    apply le_trans _ nn
    simpa using (pow_le_pow_right₀ H1 (by decide : 1 ≤ 1000) : H^1 ≤ H^1000)
  have lower (a : ℕ) (p : 0 < a) (le : a ≤ n) : n ≤ 2*a*(n/a) := by
    have one : 1 ≤ n/a := (Nat.le_div_iff_mul_le p).mpr (by simpa using le)
    linarith only [Nat.lt_mul_div_succ n p,Nat.mul_le_mul_left a one]
  have hd : n ≤ 2*(10^28)*d := lower _ (by decide) (by omega)
  have hh : n ≤ 2*H*h := lower _ H1 Hn
  have cap : P*k ≤ q := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < U)).mpr
    have inc : U*P ≤ H^1000 := by
      apply le_trans _ (pow_le_pow_right₀ H1 (by decide : 141 ≤ 1000))
      rw [pow_succ']
      exact Nat.mul_le_mul_right _ (by unfold U; omega)
    linarith only [Nat.mul_le_mul_right k inc,girth]
  have pb : b ≤ P*k := Nat.mul_le_mul_right _ (pow_le_pow_right₀ H1 (by decide : 2 ≤ 140))
  have kb : k ≤ P*k := by simpa using Nat.mul_le_mul_right k (show 1 ≤ P from one_le_pow₀ H1)
  have hq : h ≤ q := Nat.div_le_div_left (by unfold U; omega : U ≤ H) (by decide)
  have qu : 10^70*q ≤ n := Nat.mul_div_le n U
  have first : n*k+h*k ≤ h*b := by
    have hi : 2*H+1 ≤ H^2 := by nlinarith [show 4 ≤ H by omega]
    unfold b
    linarith only [Nat.mul_le_mul_right k hh,Nat.mul_le_mul_right (h*k) hi]
  have cnt : c*n+n*b+2*(P*n)*k ≤ d*(50*d) := by
    unfold c
    linarith only [Nat.mul_le_mul_right n (pb.trans cap),Nat.mul_le_mul_right n cap,
      Nat.mul_le_mul_right n qu,Nat.pow_le_pow_left hd 2,Nat.zero_le (d^2)]
  have fourth : P*(2*k)+4*k ≤ c := by
    unfold c
    linarith only [cap,kb,Nat.zero_le q]
  exact ⟨first,by omega,cnt,fourth,by change 100*h ≤ c; unfold c; omega,
    by change c ≤ 100*d; unfold c; omega⟩

end RotaHighGirth.Growing.ESpread
