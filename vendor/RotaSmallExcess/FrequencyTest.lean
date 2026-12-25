module
public import RotaSmallExcess.Grid
public import Mathlib.Basic.Real.Basic

/-! The explicit frequency test in Section 3. Quantities k and d are the
number of placed labels and an upper bound on the remaining deficits.
The test works with any admissible real δ and preserves all occupied cells. -/

@[expose] public section
namespace RotaSmallExcess
open scoped Classical

/-- The paper's T(δ) at starting part size N₀. -/
def AtDensity (δ : ℝ) (N₀ : ℕ) : Prop :=
  TriangleBound (fun N D => (1 - δ) * N ≤ (D : ℝ)) N₀

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]
variable {B : X → Z → Prop} {C : Y → Z → Prop} {p : Z → Prop} {T : X → Y → Z → Prop}

/-- The two frequency inequalities suffice for a completion, with the same
target columns, extending the original placement entry by entry. -/
theorem Placed.frequencyTest {n q k d N₀ : ℕ} {δ : ℝ}
    (external : AtDensity δ N₀) (hδ : δ < 1/5) (pos : 1 ≤ N₀)
    (nx : Fintype.card X = n) (ny : Fintype.card Y = n) (nz : Fintype.card Z = n+q)
    (rows : ∀ i, num (B i) = n) (cols : ∀ j, num (C j) = n)
    (freq : ∀ l, num (fun i => B i l) = num (fun j => C j l))
    (h : Placed B C p T) (np : num p = k)
    (high : ∀ l, ¬p l → n ≤ num (fun i => B i l) + d)
    (hk : q ≤ k) (enough : N₀ ≤ n-(k-q))
    (dk : (k : ℝ) ≤ δ * ↑(n-(k-q))) (dd : ((d+(k-q) : ℕ) : ℝ) ≤ δ * ↑(n-(k-q))) :
    ∃ U, Placed B C (fun _ => True) U ∧ ∀ i j z, T i j z → U i j z := by
  let N := n - (k - q)
  let m := max k (d+(k-q))
  have cap : (m : ℝ) ≤ δ * N := by
    simp only [m, Nat.cast_max]
    exact max_le dk dd
  have small : 5*m ≤ N := by
    have ub := mul_le_mul_of_nonneg_right hδ.le (Nat.cast_nonneg (α := ℝ) N)
    have : 5 * (m : ℝ) ≤ N := by linarith
    exact_mod_cast this
  apply h.completeAt (P := fun N D => (1 - δ) * N ≤ (D : ℝ)) external nx ny nz
    rows cols freq np high hk (by omega) enough small
  change (1 - δ) * N ≤ ((N - m : ℕ) : ℝ)
  rw [Nat.cast_sub (show m ≤ N by omega)]
  linarith

end RotaSmallExcess
