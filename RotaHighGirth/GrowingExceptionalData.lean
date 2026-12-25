module

public import RotaHighGirth.GrowingReservation

/-! Input estimates for the exceptional case of Part I. -/

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k b : ℕ}
variable {B : Fin n → Finset E} {H T W Y U : Finset E} {X : Finset (Fin n)} {i₀ : Fin n}

/-- All bounds are integral. The gap is b, the target per deletion is
100*b, and b*(k+1) controls the numbers of omitted and intermediate labels. -/
structure ExceptionalData (M : Matroid E) (B : Fin n → Finset E)
    (H T W Y : Finset E) (X : Finset (Fin n)) (i₀ : Fin n) (k b : ℕ) : Prop where
  pos : 1 ≤ b
  power : 4*n*n ≤ 2^(100*b)
  large : 2*10^8*(b*(k+1)) ≤ n
  ground : (H : Set E) ⊆ M.E
  lower : n ≤ H.card + b*(k+1)
  upper : H.card ≤ n + b*(k+1)
  often : ∀ e ∈ H, n < freq B e + b
  apart : Disjoint H T
  thin : T.card ≤ 2*(b*(k+1))
  gap : ∀ e ∈ T, freq B e + b ≤ n
  heavy : ∀ e ∈ T, n/100 < freq B e
  rare : ∀ e ∉ H, e ∉ T → freq B e ≤ n/100
  special : i₀ ∈ X
  few : X.card ≤ b
  regular : ∀ i ∉ X, (B i \ (H ∪ T)).card ≤ n/1000
  exceptional : ∀ i ∈ X, i ≠ i₀ → n ≤ 1000*(B i \ (H ∪ T)).card
  base : (M ／ (H : Set E)).IsBase Y
  inside : Y ⊆ B i₀
  pool : W ⊆ B i₀
  free : Disjoint Y W
  outside : Disjoint H W
  noInter : Disjoint T W
  many : 10^8*(b*(k+1)) ≤ W.card
  low : ∀ e ∈ W, freq B e ≤ 1000*b
  total : (∑ e ∈ H, (n - freq B e)) ≤ 2*b*(b*(k+1))

theorem ExceptionalData.deficitBound (h : ExceptionalData M B H T W Y X i₀ k b) :
    k ≤ b*(k+1) :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ h.pos)

/-- Number of unmarked intermediate entries. -/
def intermediateTotal (B : Fin n → Finset E) (T : Finset E)
    (O : Fin n → Fin n → E) (L : Fin n → Finset (Fin n)) : ℕ :=
  ∑ i, (T ∩ unplaced B O L i).card

/-- Number of unmarked sparse entries. -/
def sparseTotal (B : Fin n → Finset E) (H T : Finset E)
    (O : Fin n → Fin n → E) (L : Fin n → Finset (Fin n)) : ℕ :=
  ∑ i, (unplaced B O L i \ (H ∪ T)).card

variable {G : Finset E} {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

theorem Reservation.intermediateEq (p : Reservation M B G O L) (sizes : ∀ i, (B i).card = n)
    (T : Finset E) :
    intermediateTotal B T O L =
      ∑ x ∈ T, (freq B x - (univ.filter fun j => x ∈ (L j).image (O j)).card) := by
  rw [intermediateTotal, sumFrequency]
  apply sum_congr rfl
  intro x _
  have eq := (rowsFromMask sizes p.row p.inj).frequencies x
  rw [eq]
  exact (Nat.add_sub_cancel ..).symm

theorem Reservation.excessSplit (p : Reservation M B G O L) (sub : G ⊆ H)
    (sizes : ∀ i, (B i).card = n) (apart : Disjoint H T) :
    (∑ j, projectedExcess H O L j) + sparseTotal B H T O L + intermediateTotal B T O L =
      ∑ e ∈ H, (n - freq B e) := by
  rw [← p.excessTotal sub sizes, add_assoc, sparseTotal, intermediateTotal,
    ← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  let A := unplaced B O L i
  have eq : (A \ H) ∩ T = T ∩ A := by
    ext x
    simp only [mem_sdiff, mem_inter]
    exact ⟨fun h => ⟨h.2,h.1.1⟩, fun h => ⟨⟨h.2,disjoint_right.mp apart h.1⟩,h.1⟩⟩
  have step := card_sdiff_add_card_inter (A \ H) T
  rwa [eq, sdiff_sdiff_left] at step

theorem ExceptionalData.width (h : ExceptionalData M B H T W Y X i₀ k b)
    (bd : (n : ℕ∞) ≤ M.eRk G + (((n - H.card) + 2*k : ℕ) : ℕ∞)) :
    n - rank M G ≤ 3*(b*(k+1)) := by
  rw [← rankCast, ← Nat.cast_add, ENat.natCast_le_natCast] at bd
  have := h.lower
  have := h.deficitBound
  have : b ≤ b*(k+1) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- A single power bound handles every possible projection and pool. -/
theorem ExceptionalData.tests (h : ExceptionalData M B H T W Y X i₀ k b)
    (sizes : ∀ i, (B i).card = n) : 2*H.card*W.card ≤ 2^(100*b) := by
  have := h.upper
  have := h.large
  have hH : 2*H.card ≤ 4*n := by omega
  exact (Nat.mul_le_mul hH ((card_le_card h.pool).trans_eq (sizes i₀))).trans h.power

theorem ExceptionalData.projectRoom (h : ExceptionalData M B H T W Y X i₀ k b) :
    6*(100*(100*b)+1000*b)*k < W.card ∧
    n+3*k+6*(100*(100*b)+1000*b)*k ≤ H.card+W.card ∧
    100*(100*b)*(2*k)+1000*b+10*(b*(k+1)) ≤ W.card := by
  have := h.many
  have := h.lower
  have := h.pos
  have := h.deficitBound
  have eq : 6*(100*(100*b)+1000*b)*k = 66000*(b*k) := by ring
  have eq' : 100*(100*b)*(2*k) = 20000*(b*k) := by ring
  have add : b*(k+1) = b*k+b := by ring
  omega

end RotaHighGirth.Growing
