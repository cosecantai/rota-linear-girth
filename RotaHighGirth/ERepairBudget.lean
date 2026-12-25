module
public import RotaHighGirth.ERepairStep

/-! Two-level repair budgets. Use 16^(j+1) times the restart budget
for the inner induction, and 256^(p+1) for the outer induction. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

namespace Budget

def T (p : ℕ) := 256^(p+1)
def Q (p : ℕ) := 256^((p+1)/2)
def units (p j : ℕ) := 16^(j+1)*Q p
def ceiling (H p : ℕ) := H / 65536^(p-1) + 1
def valid (H p : ℕ) := 65536^(p-1) ≤ H
def width (b H h : ℕ) := if h = H then 4*b*h else 2*b*h

theorem unitsSmall {p j : ℕ} (sub : j ≤ p) : units p j ≤ T p := by
  unfold units T Q
  rw [show 256 = (16:ℕ)^2 by decide,← pow_mul,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem innerPay {p j : ℕ} : b+9*(b*units p j) ≤ b*units p (j+1) := by
  have h : 0 < units p j := by unfold units Q;positivity
  have eq : units p (j+1) = 16*units p j := by unfold units; rw [pow_succ _ (j+1)]; ring
  rw [eq]
  linarith [Nat.mul_le_mul_left b h]

theorem restartPay (p j : ℕ) : b+9*(b*Q p) ≤ b*units p j := by
  have q : 0 < Q p := by unfold Q; positivity
  have lb : 16*Q p ≤ units p j := Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)
  linarith [Nat.mul_le_mul_left b q,Nat.mul_le_mul_left b lb]

theorem smallT {H p : ℕ} (ok : valid H p) : T p ≤ 65536*H := by
  unfold valid at ok
  calc
    _ ≤ 256^(2+2*(p-1)) := Nat.pow_le_pow_right (by decide) (by omega)
    _ = 65536*65536^(p-1) := by rw [pow_add,pow_mul];rfl
    _ ≤ _ := Nat.mul_le_mul_left _ ok

theorem restartSize {H p : ℕ} (ok : valid H p) (pos : 0 < H) :
    ∃ v : ℕ, 0 < v ∧ v ≤ H ∧ T p * v ≤ 33554432*H ∧
      (v = H ∨ ∃ q < p, valid H q ∧ T q = Q p ∧ H ≤ 65536^q*v ∧ v ≤ ceiling H q ∧
        ceiling H p + p + 1 ≤ v) := by
  by_cases low : p ≤ 2
  · have le : T p ≤ 33554432 := (Nat.pow_le_pow_right (by decide : 0 < (256:ℕ))
        (by omega : p+1 ≤ 3)).trans (by decide)
    exact ⟨H,pos,le_rfl,Nat.mul_le_mul_right _ le,Or.inl rfl⟩
  let q := (p-1)/2
  let v := H/65536^q+1
  have hq : 0 < q := by unfold q;omega
  have lt : q < p := by unfold q;omega
  have ok' : valid H q := (Nat.pow_le_pow_right (by decide : 0 < (65536:ℕ))
    (by omega : q-1 ≤ p-1)).trans ok
  have den : 2 ≤ 65536^q := (show 2 ≤ (65536:ℕ) by decide).trans
    (Nat.le_self_pow (by omega) _)
  have up : v ≤ H := by
    have := (Nat.mul_le_mul_left (H/65536^q) den).trans (Nat.div_mul_le_self ..)
    unfold v
    omega
  have scale : T p ≤ 16777216 * 65536^q := by
    calc
      _ ≤ 256^(3+2*q) := Nat.pow_le_pow_right (by decide) (by unfold q;omega)
      _ = _ := by rw [pow_add,pow_mul];rfl
  have tv : T p * v ≤ 33554432*H := by
    unfold v
    rw [mul_add,mul_one]
    have a := Nat.mul_le_mul_right (H/65536^q) scale
    have b := Nat.div_mul_le_self H (65536^q)
    linarith [smallT ok]
  refine ⟨v,Nat.succ_pos _,up,tv,Or.inr ⟨q,lt,ok',?_,?_,?_,?_⟩⟩
  · unfold T Q
    congr 1
    unfold q
    omega
  · unfold v
    rw [mul_comm]
    exact (Nat.lt_mul_div_succ H (by omega : 0 < 65536^q)).le.trans_eq (mul_comm ..)
  · unfold v ceiling
    exact Nat.add_le_add_right (Nat.div_le_div_left
      (Nat.pow_le_pow_right (by decide) (by omega : q-1 ≤ q)) (by positivity)) _
  let r := p-1-q
  have sum : q+r=p-1 := by unfold r;omega
  have rp : 0 < r := by unfold r q;omega
  have big : p+2 ≤ 65536^r := by
    have pow : 65535*r + 1 ≤ (65536:ℕ)^r := by
      induction r with
      | zero => simp
      | succ r ih =>
        rw [pow_succ]
        omega
    have : p ≤ 2*r+2 := by unfold r q;omega
    omega
  let x := H/65536^(p-1)
  have xp : 1 ≤ x := Nat.div_pos ok (by positivity)
  have low : x*65536^r ≤ H/65536^q := by
    rw [Nat.le_div_iff_mul_le (by positivity : 0 < 65536^q),mul_assoc,mul_comm (65536^r),
      ← pow_add,sum]
    exact Nat.div_mul_le_self ..
  change x+1+p+1 ≤ H/65536^q+1
  have extra := (Nat.mul_le_mul_left x big).trans low
  linarith [Nat.mul_le_mul_left (p+1) xp]

end Budget
end RotaHighGirth.Growing.ESpread
