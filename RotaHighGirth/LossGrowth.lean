module
public import RotaHighGirth.LossArrivals

/-! Count arrivals by their original source occurrence and target.
Each source may use a different witness for every outgoing edge. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

variable {b L : ℕ} {U X : Finset E} {Y R : Fin n → Finset E}

def hot (Y : Fin n → Finset E) (k : ℕ) := univ.filter fun j => k < (Y j).card

def destinations (Y : Fin n → Finset E) (x : E) := univ.filter fun j => x ∈ Y j

structure Scale (n k b L : ℕ) : Prop where
  pos : 1 ≤ k
  large : 10^6*k^2 ≤ n
  small : 10000*b ≤ n
  slack : 1000*k*(L+1) ≤ b
  grow : n*k^L < b^L

theorem Scale.cost (h : Scale n k b L) : 1000*k ≤ b :=
  (Nat.le_mul_of_pos_right (1000*k) (Nat.succ_pos _)).trans h.slack

theorem Scale.width (h : Scale n k b L) : 1000000*k ≤ n := by
  nlinarith [h.large,h.pos]

theorem Scale.depth (h : Scale n k b L) : k*(L+5) + b + 4*k ≤ 2*b := by
  have e : 1000*(k*L)+1000*k ≤ b := by linarith [h.slack]
  rw [Nat.mul_add]
  omega

theorem splitCounts (X : Finset E) (Y : Fin n → Finset E) (d k q : ℕ)
    (many : ∀ x ∈ X, d ≤ (destinations Y x).card) :
    d * X.card ≤ k*n + q*(hot Y k).card + X.card*(hot Y q).card := by
  have upper (j : Fin n) : (X.filter (fun x => x ∈ Y j)).card ≤ k +
      (if k < (Y j).card then q else 0) + (if q < (Y j).card then X.card else 0) := by
    have a := card_le_card (filter_subset (fun x => x ∈ Y j) X)
    have c := card_le_card (show X.filter (fun x => x ∈ Y j) ⊆ Y j from
      fun x h => (mem_filter.mp h).2)
    split <;> split <;> omega
  have le := (sum_le_sum (s:=X) many)
  unfold destinations at le
  rw [countEdges X univ (fun x j => x ∈ Y j),sum_const,smul_eq_mul,mul_comm] at le
  apply le.trans
  apply (sum_le_sum (s:=univ) (fun j _ => upper j)).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,card_univ,Fintype.card_fin]
  unfold hot
  exact le_of_eq (by ring)

theorem Scale.second (h : Scale n k b L)
    (thin : 100*b*n ≤ X.card*(10*k))
    (many : ∀ x ∈ X, 1000*b ≤ (destinations Y x).card) :
    100*b ≤ (hot Y k).card := by
  have count := splitCounts X Y (1000*b) k k many
  have size : (hot Y k).card ≤ n := by simpa using card_le_card (subset_univ (hot Y k))
  have p := h.pos
  have width := h.width
  have x : n ≤ X.card := by
    by_contra! bad
    have u := Nat.mul_le_mul_right n h.cost
    nlinarith [Nat.mul_lt_mul_of_pos_right bad (show 0 < 10*k by omega)]
  by_contra! few
  have xn := Nat.mul_le_mul_left k x
  have a := Nat.mul_le_mul_left k size
  have m := Nat.mul_le_mul_left X.card few.le
  have c := Nat.mul_le_mul_right X.card h.cost
  nlinarith

theorem Scale.step (h : Scale n k b L) (p : ℕ)
    (wide : 100*b ≤ p) (broad : p*n ≤ 2*X.card)
    (many : ∀ x ∈ X, 1000*b ≤ (destinations Y x).card)
    (weak : (hot Y (4*k*n)).card < 100*b) :
    p*b ≤ (hot Y k).card * k := by
  have count := splitCounts X Y (1000*b) k (4*k*n) many
  have small := Nat.mul_le_mul_left X.card weak.le
  have nn : 0 < n := by have := h.width; have := h.pos; omega
  have c : k ≤ p*b := by
    have := h.cost
    have := h.pos
    exact (show k ≤ p by omega).trans (Nat.le_mul_of_pos_right p (by omega))
  apply le_of_mul_le_mul_right _ nn
  linarith [Nat.mul_le_mul_right b broad,Nat.mul_le_mul_right n c,Nat.zero_le (X.card*b)]

theorem Scale.shortSize (h : Scale n k b L) (r : ℕ) (long : n/(3*(k+2)) < r+3*k) :
    n ≤ r * (10*k) := by
  have w := h.large
  have p := h.pos
  have div := (Nat.div_lt_iff_lt_mul (by omega : 0 < 3*(k+2))).mp long
  nlinarith [Nat.mul_le_mul_left r p,mul_self_le_mul_self (Nat.zero_le _) p,
    Nat.mul_le_mul_left k p]

theorem Scale.force (h : Scale n k b L) (P : ℕ → ℕ)
    (init : 100*b ≤ P 0) (size : ∀ i, P i ≤ n)
    (step : ∀ i < L, 100*b ≤ P i → P i*b ≤ P (i+1)*k) : False := by
  have bp := h.cost
  have kp := h.pos
  have high (i) (bound : i ≤ L) :
      100*b ≤ P i ∧ b^i ≤ P i*k^i := by
    induction i with
    | zero => simp; omega
    | succ i ih =>
      obtain ⟨a,c⟩ := ih (by omega)
      have t := step i bound a
      refine ⟨?_,?_⟩
      · apply le_of_mul_le_mul_right _ (show 0 < k by omega)
        exact (Nat.mul_le_mul a (by omega : k ≤ b)).trans t
      rw [pow_succ,pow_succ]
      apply (Nat.mul_le_mul_right b c).trans
      have := Nat.mul_le_mul_right (k^i) t
      linarith
  exact h.grow.not_ge ((high L le_rfl).2.trans (Nat.mul_le_mul_right _ (size L)))

end RotaHighGirth.Growing.Loss
