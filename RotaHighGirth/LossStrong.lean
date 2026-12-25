module
public import RotaHighGirth.LossReach

/-! Nearly every free position in a strongly hit column has witnesses
from k+1 different incoming rows. -/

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

def witnesses (M : Matroid E) (C F Y : Fin n → Finset E) (row : E → Fin n) (j : Fin n) (x : E) :=
  (F j).filter fun y => x ∈ opens M C F Y row j y

def weakSet (M : Matroid E) (C F Y : Fin n → Finset E) (row : E → Fin n) (j : Fin n) (k : ℕ) :=
  (F j).filter fun z => (witnesses M C F Y row j z).card ≤ k

theorem Arrivals.strong (h : Arena M U k A C F row) (r : Arrivals M U A C F Y row b)
    (large : 4*k*n < (Y j).card) : (weakSet M C F Y row j k).card ≤ 8*k := by
  let T := (F j).filter fun y => k < (incoming row Y j y).card
  let W := weakSet M C F Y row j k
  have many : 3*k < T.card := by
    by_contra! few
    have one (y) (_hy : y ∈ F j) :
        (incoming row Y j y).card ≤ k + (if k < (incoming row Y j y).card then n else 0) := by
      have c := (card_le_card (r.target j y)).trans (h.cap (row y))
      split <;> omega
    have le := sum_le_sum one
    rw [r.sum h,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at le
    change (Y j).card ≤ (F j).card*k + T.card*n at le
    linarith [Nat.mul_le_mul_right n few,Nat.mul_le_mul_right k (h.le j)]
  have upper : ∑ z ∈ W, (T.filter (fun y => z ∈ opens M C F Y row j y)).card ≤ W.card*k := by
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro z hz
    exact (card_le_card (filter_subset_filter _ (show T ⊆ F j from filter_subset _ _))).trans
      (mem_filter.mp hz).2
  rw [countEdges W T (fun z y => z ∈ opens M C F Y row j y)] at upper
  have lower (y) (hy : y ∈ T) :
      W.card ≤ (W.filter (fun z => z ∈ opens M C F Y row j y)).card + 4*k := by
    obtain ⟨yf,big⟩ := mem_filter.mp hy
    have wide := r.wide h yf big
    have union : W ∪ opens M C F Y row j y ⊆ F j :=
      union_subset (filter_subset _ _) (filter_subset _ _)
    have le := (card_le_card union).trans (h.le j)
    have eq := card_union_add_card_inter W (opens M C F Y row j y)
    rw [filter_mem_eq_inter]
    omega
  have low := sum_le_sum lower
  rw [sum_add_distrib,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at low
  change W.card ≤ 8*k
  by_contra! bad
  linarith [Nat.mul_lt_mul_of_pos_left many (show 0 < W.card by omega),
    Nat.mul_lt_mul_of_pos_left bad (show 0 < T.card by omega),Nat.zero_le (W.card*k)]

end RotaHighGirth.Growing.Loss
