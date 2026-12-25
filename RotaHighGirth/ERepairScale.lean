module
public import RotaHighGirth.ERepairBudget

/-! Uniform numerical estimates for the two-level induction. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}
variable {W J : Finset (Fin n)} {U H : Fin n → Grid n E}
  {m s a u f w a' v t : ℕ} {q : Fin n → ℕ}

theorem Rule.relax (rule : Rule M B O L G₀ k C h a s f w)
    {f' w' : ℕ} (close : a' ≤ a) (cost : s ≤ t) (few : f' ≤ f) (vary : w' ≤ w) :
    Rule M B O L G₀ k C h a' t f' w' := by
  intro q X Z I W U V d hz hw
  have d' : Family M B O L G₀ q X Z I W U V k h a s C :=
    ⟨d.nz,d.size,d.pos,d.high,d.cap,d.free,d.ref,d.locks,d.proper,d.keeps,
      fun i hi => (Nat.add_le_add_left cost _).trans (d.near i hi),
      fun i hi => (d.close i hi).trans close,d.agree,d.deficit,d.meets,d.width,d.terminal⟩
  obtain ⟨i,hi,Q,ans⟩ := rule _ _ _ _ _ _ _ d' (hz.trans few) (hw.trans vary)
  exact ⟨i,hi,Q,ans.proper,ans.keeps,ans.agrees,ans.meets,ans.cost.trans cost⟩

namespace Budget
variable {p H : ℕ}

theorem stretch {h H : ℕ} (low : h < H) (b : ℕ) :
    width b H h + min (65536*h) H*b ≤ width b H (min (65536*h) H) := by
  unfold width
  rw [ite_eq_right low.ne]
  by_cases tall : H ≤ 65536*h
  · rw [min_eq_right tall,ite_eq_left rfl]
    linarith [Nat.mul_le_mul_left b low.le,Nat.zero_le (b*H)]
  rw [min_eq_left (not_le.mp tall).le,ite_eq_right (not_le.mp tall).ne]
  linarith [Nat.zero_le (b*h)]

theorem chargeSupply (room : 10^12*b*D*k ≤ n) (plenty : 10^6*(D+b) ≤ P)
    (dp : 0 < D) (kp : 0 < k) (hp : 0 < h) (np : 0 < n)
    (bound : T p*v ≤ 33554432*(2*k)) (vp : 0 < v) (near : a ≤ 10*b*T p)
    (few : f ≤ 8*h) (cap : m ≤ 65536*h) :
    n*(width b (2*k) h+(f+1)+9*m*D) + h*(a+a*(10*v*D)) < P*n*h := by
  have prod : a*v*D ≤ 10*b*D*(33554432*(2*k)) := by
    have q := Nat.mul_le_mul_right (v*D) near
    have r := Nat.mul_le_mul_left (10*b*D) bound
    linarith
  have one : a ≤ a*v*D := by
    have := Nat.mul_le_mul_left a (Nat.mul_pos vp dp)
    linarith
  have small : a+a*(10*v*D) ≤ n := by linarith
  have w : width b (2*k) h ≤ 4*b*h := by unfold width;split <;> linarith [Nat.zero_le (b*h)]
  have num : width b (2*k) h+(f+1)+9*m*D+h < P*h := by
    have h1 := Nat.mul_le_mul_right h plenty
    have h2 := Nat.mul_le_mul_right D cap
    have h3 := Nat.mul_le_mul_right h dp
    linarith [Nat.zero_le (b*h)]
  linarith only [Nat.mul_le_mul_left h small,Nat.mul_lt_mul_of_pos_left num np]

theorem localBound (ok : valid (2*k) p) (allow : 10^9*b*k ≤ A) : 10*b*T p ≤ A := by
  have := Nat.mul_le_mul_left (10*b) (smallT ok)
  linarith [Nat.zero_le (b*k)]

theorem wideBudget (allow : 10^9*b*k ≤ A) (kp : 0 < k) (bp : 0 < b)
    (high : h ≤ 2*k) (few : f ≤ 8*h) :
    f+8 ≤ A ∧ width b (2*k) h ≤ A := by
  have q := Nat.mul_le_mul_right k bp
  have r := Nat.mul_le_mul_left b high
  unfold width
  split <;> constructor <;> linarith [Nat.zero_le (b*h)]

end Budget
end RotaHighGirth.Growing.ESpread
