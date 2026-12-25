module
public import RotaHighGirth.ERepairLevels

/-! Geometric summation over deficit bands. Truncating the level at p
and then incrementing p charges at most H / 65536^p positions. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

namespace Budget

theorem existsLevel (H i : ℕ) : ∃ p : ℕ, H ≤ 65536^p*(i+1) := by
  use H
  have h : H ≤ (65536:ℕ)^H := by
    induction H with
    | zero => simp
    | succ H ih =>
      have big : 0 < (65536:ℕ)^H := by positivity
      rw [pow_succ]
      omega
  exact h.trans (Nat.le_mul_of_pos_right _ (by omega))

def level (H i : ℕ) := Nat.find (existsLevel H i)

theorem enoughLevel (H i : ℕ) : H ≤ 65536^(level H i)*(i+1) :=
  Nat.find_spec (existsLevel H i)

theorem earlier {H i p : ℕ} (lt : p < level H i) : 65536^p*(i+1) < H :=
  not_le.mp (Nat.find_min (existsLevel H i) lt)

theorem levelValid {H i : ℕ} (le : i+1 ≤ H) :
    valid H (level H i) ∧ i+1 ≤ ceiling H (level H i) := by
  unfold valid ceiling
  by_cases z : level H i = 0
  · simp [z];omega
  have lt := earlier (by omega : level H i - 1 < level H i)
  have bound : i+1 ≤ H/65536^(level H i-1) :=
    (Nat.le_div_iff_mul_le (by positivity)).mpr ((mul_comm ..).trans_le lt.le)
  exact ⟨(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans lt.le,by omega⟩

def truncCost (H k p : ℕ) := ∑ i ∈ range k, T (min (level H i) p)

theorem oneBand (H k p : ℕ) :
    truncCost H k (p+1) ≤ truncCost H k p + (H/65536^p)*T (p+1) := by
  let D := (range k).filter fun i => p < level H i
  have bound : D.card ≤ H/65536^p := by
    apply le_trans _ (card_range _).le
    apply card_le_card
    intro i hi
    apply mem_range.mpr
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 65536^p)).mpr
      ((mul_comm ..).trans_le (earlier (mem_filter.mp hi).2).le)
  have per (i) (_ : i ∈ range k) :
      T (min (level H i) (p+1)) ≤ T (min (level H i) p) +
        if p < level H i then T (p+1) else 0 := by
    split
    · rename_i g
      rw [min_eq_right g]
      omega
    rename_i g
    rw [min_eq_left (by omega),min_eq_left (by omega)]
    omega
  have h := sum_le_sum per
  rw [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at h
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ bound) _)

theorem weightedBound (H k p : ℕ) :
    256^p * truncCost H k p + 131072*H ≤ 256^p * (256*k + 131072*H) := by
  induction p with
  | zero =>
    simp [truncCost,T,mul_comm]
  | succ p ih =>
    have le := Nat.mul_le_mul_left (256^p) (oneBand H k p)
    have eq : 256^p * T (p+1) = 65536*65536^p := by
      unfold T
      rw [← pow_add,show p+(p+1+1) = 2+2*p by omega,pow_add,pow_mul]
      rfl
    have inc : 256^p*((H/65536^p)*T (p+1)) ≤ 65536*H := by
      rw [← mul_assoc,mul_comm (256^p),mul_assoc,eq,mul_left_comm]
      exact Nat.mul_le_mul_left _ (Nat.div_mul_le_self ..)
    rw [pow_succ]
    linarith

def price (k i : ℕ) := T (level (2*k) i)
def remaining (k a : ℕ) := ∑ i ∈ range a, price k i

theorem allPrices (k : ℕ) : remaining k k ≤ 1000000*k := by
  let p := (range k).sup (level (2*k))
  have eq : remaining k k = truncCost (2*k) k p := by
    unfold remaining truncCost
    apply sum_congr rfl
    intro i hi
    rw [min_eq_left (show level (2*k) i ≤ p from Finset.le_sup hi)]
    rfl
  rw [eq]
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (256:ℕ)^p)
  have q := weightedBound (2*k) k p
  linarith [Nat.zero_le ((256:ℕ)^p*k)]

theorem remainingMono (k : ℕ) {a b : ℕ} (le : a ≤ b) :
    remaining k a ≤ remaining k b :=
  sum_le_sum_of_subset (range_mono le)

end Budget
end RotaHighGirth.Growing.ESpread
