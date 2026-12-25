module
public import RotaHighGirth.LossMissed

/-! Any deficient column admits an improving path in a fresh grid. Columns on the path are distinct, with no unavailable column used as a destination. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}
variable {b L : ℕ} {U : Finset E}
  {A C F Y R : Fin n → Finset E} {row : E → Fin n}
  {x y : E} {S : Finset (Fin n)}

variable {D G : Finset E} {i s : Fin n} {W : Finset (Fin n)} {t' : ℕ}

theorem Arrivals.cover (h : Arena M U k A C F row) (q : Scale n k b L)
    (small : W.card ≤ b) (r : Arrivals M U A C F (land M U C F row s W t') row b)
    (len : t' ≤ L+3) (strong : j ∈ hot (land M U C F row s W t') (4*k*n)) :
    lost F (land M U C F row s W (t'+1)) row j ≤ 10*b*n := by
  let Y₀ := land M U C F row s W t'
  let T := weakSet M C F Y₀ row j k
  have few : T.card ≤ 8*k := r.strong h (mem_filter.mp strong).2
  have one (x) (hx : x ∈ F j) :
      (mates F row x \ destinations (land M U C F row s W (t'+1)) x).card ≤
        2*b + (if (witnesses M C F Y₀ row j x).card ≤ k then n else 0) := by
    split
    · exact ((card_le_univ _).trans_eq (Fintype.card_fin _)).trans (Nat.le_add_left ..)
    next bad => exact (r.missed h q small len hx (lt_of_not_ge bad)).trans (by simp)
  have le := sum_le_sum one
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at le
  apply le.trans
  change (F j).card*(2*b) + T.card*n ≤ _
  have bound : T.card ≤ 8*b := by have := q.cost; omega
  linarith [Nat.mul_le_mul_right n bound,Nat.mul_le_mul_right (2*b) (h.le j)]

theorem improvingPath (h : Arena M U k A C F row) (q : Scale n k b L)
    (many : ∀ i, 98*n ≤ 100*(A i).card) (fresh : Fresh M A C F b)
    (small : W.card ≤ b) (deficit : rank M (C s) < n)
    (clear : ∀ i, 4000*b ≤ (misses (A i) (M.closure (C s))).card) :
    ∃ i x y, Flight M C F row s W (L+4) i x y ∧
      rank M (C i) ≤ rank M (replaced (C i) x y) := by
  by_contra! bad
  have stop : Stalled M C F row s W (L+4) := bad
  let Z (i : ℕ) := land M U C F row s W (i+1)
  have arr (i) (hi : i ≤ L+3) : Arrivals M U A C F (Z i) row b :=
    stop.lands h fresh (by omega)
  refine noExpansion h q many Z arr (h.seed q small deficit clear) ?_ ?_
  · intro i hi x hx
    exact (arr i (by omega)).send h q small fresh (by omega) hx
  intro i hi j hj
  exact (arr i (by omega)).cover h q small (by omega) hj

end RotaHighGirth.Growing.Loss
