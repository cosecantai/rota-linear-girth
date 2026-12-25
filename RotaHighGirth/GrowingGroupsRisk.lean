module

public import RotaHighGirth.GrowingGroups

@[expose] public section
namespace RotaHighGirth.Growing.Request

/-- Clear denominators in the union bound for groups. A 24th power of the
mark threshold saves one factor of n, and a 96th power saves four. -/
theorem groupRiskOfScale {n G M R K : ℕ} (pos : 0 < G) (few : G ≤ n)
    (marks : M ^ 24 * n ≤ R ^ 24) (scale : 2 * R ≤ K * G) (large : K ^ 96 < n) :
    n ^ 2 * G * (2 * M) ^ 96 < G ^ 96 := by
  have gain : (2 * M) ^ 96 * n ^ 4 ≤ (2 * R) ^ 96 := by
    have h := Nat.pow_le_pow_left marks 4
    rw [mul_pow,← pow_mul,← pow_mul] at h
    rw [mul_pow,mul_assoc,mul_pow]
    exact Nat.mul_le_mul_left _ h
  have scaled := Nat.pow_le_pow_left scale 96
  rw [mul_pow K G] at scaled
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  calc
    _ ≤ n * (n ^ 2 * n * (2 * M) ^ 96) :=
      Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ few))
    _ = (2 * M) ^ 96 * n ^ 4 := by
      rw [pow_succ n 3,pow_succ n 2]
      ac_rfl
    _ ≤ K ^ 96 * G ^ 96 := gain.trans scaled
    _ < n * G ^ 96 := Nat.mul_lt_mul_of_pos_right large (pow_pos pos _)

/-- Numerical form for at most n groups and R at most 200000 times G. -/
theorem groupRisk {n G M R : ℕ} (pos : 0 < G) (few : G ≤ n)
    (marks : M ^ 24 * n ≤ R ^ 24) (scale : R ≤ 200000 * G)
    (large : 400000 ^ 96 < n) : n ^ 2 * G * (2 * M) ^ 96 < G ^ 96 :=
  groupRiskOfScale pos few marks (by omega) large

end RotaHighGirth.Growing.Request
