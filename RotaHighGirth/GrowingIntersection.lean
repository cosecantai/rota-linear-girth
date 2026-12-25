module
public import RotaHighGirth.GrowingFailure

/-! Intersecting the obstruction with the current set in Part F.
The potential weights the regular-row error twice. Its slack pays for the
nonmodular correction on every surviving exceptional column at once. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset RotaAllocation RotaRectangular
open scoped Classical
variable {E : Type*} [DecidableEq E] {ρ : Finset E → ℕ}
  {m n t b K : ℕ} {A J : Finset E} {U B : Fin m → Finset E}
  {T F V W : Fin n → Finset E} {R C : Finset (Fin n)}

def regularError (ρ : Finset E → ℕ) (B : Fin m → Finset E) (J : Finset E) :=
  ∑ i, (ρ J - (B i ∩ J).card)

def retainedGain (ρ : Finset E → ℕ) (V : Fin n → Finset E) (R : Finset (Fin n))
    (J : Finset E) :=
  ∑ j ∈ R, (ρ (J ∪ V j) - ρ J)

theorem errorMeet (law : RankLaw ρ) (rows : ∀ i, ρ (B i) = (B i).card)
    (δ : ℕ) (gap : ρ (J ∩ A) + ρ (J ∪ A) + δ = ρ J + ρ A) :
    regularError ρ B (J ∩ A) + m*δ ≤ regularError ρ B J + regularError ρ B A := by
  have h (i : Fin m) (X : Finset E) : (B i ∩ X).card ≤ ρ X :=
    (indepSubset law (rows i) inter_subset_left).symm.trans_le (law.mono inter_subset_right)
  unfold regularError
  rw [show m*δ = ∑ _ : Fin m, δ by simp,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  have c := card_union_add_card_inter (B i ∩ J) (B i ∩ A)
  rw [← inter_union_distrib_left,← inter_inter_distrib_left] at c
  have := h i (J ∪ A)
  have := h i (J ∩ A)
  omega

theorem gainMeet (law : RankLaw ρ)
    (δ : ℕ) (gap : ρ (J ∩ A) + ρ (J ∪ A) + δ = ρ J + ρ A)
    (old : ∀ j ∈ R, V j ⊆ W j) (keep : ∀ j ∈ R, V j ⊆ T j) :
    retainedGain ρ V R (J ∩ A) ≤ retainedGain ρ W R J + retainedGain ρ T R A + n*δ := by
  have size : R.card ≤ n := by simpa using card_le_univ R
  apply le_trans _ (Nat.add_le_add_left (Nat.mul_le_mul_right δ size) _)
  unfold retainedGain
  rw [← smul_eq_mul,← sum_const,← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro j hj
  have q := law.sub (J ∪ V j) (A ∪ V j)
  rw [show (J ∪ V j) ∩ (A ∪ V j) = (J ∩ A) ∪ V j by ext; simp; tauto] at q
  have := law.mono (show J ∪ A ⊆ (J ∪ V j) ∪ (A ∪ V j) from
    union_subset_union subset_union_left subset_union_left)
  have := law.mono (union_subset_union (Subset.refl J) (old j hj))
  have := law.mono (union_subset_union (Subset.refl A) (keep j hj))
  omega


theorem intersectFailure [Fintype E] (law : RankLaw ρ) (bounded : ∀ S, ρ S ≤ n)
    (dim : m+t=n) (pos : 0 < n) (few : 4*b ≤ n) (sparse : 3*t ≤ n)
    (rows : ∀ i, ρ (B i) = (B i).card)
    (sub : ∀ i, U i ⊆ A) (source : ∀ i, U i ⊆ B i)
    (often : ∀ x ∈ A, (univ.filter fun j => x ∉ F j).card ≤ b)
    (common : ∀ j, n ≤ 2*(univ.filter fun i => U i ⊆ F j).card)
    (fixed : ∀ j, T j ⊆ F j)
    (fail : ∑ j, ρ (F j) < ∑ i, (U i).card + n*t)
    (reserved : t*(n - ρ (A ∪ J)) ≤ ∑ j ∈ C, (ρ (A ∪ T j) - ρ A))
    (short : ∀ j, n ≤ ρ (F j) + 2*K)
    (prev : n < ρ J + 2*K)
    (old : ∀ j ∈ Cᶜ, V j ⊆ W j) (keep : ∀ j ∈ Cᶜ, V j ⊆ T j)
    (budget : 2*regularError ρ B J + retainedGain ρ W Cᶜ J ≤ 4*t*(n - ρ J)) :
    ρ (J ∩ A) < ρ J ∧ n < ρ (J ∩ A) + 10*K ∧
    2*regularError ρ B (J ∩ A) + retainedGain ρ V Cᶜ (J ∩ A) ≤ 4*t*(n - ρ (J ∩ A)) := by
  have ind := fun i => indepSubset law (rows i) (source i)
  have bound := failureCharge law bounded dim pos few sub ind often common fixed fail reserved
  have corank := failureCorank law dim sparse sub ind fail short
  have le : regularError ρ B A ≤ ∑ i, (ρ A - (U i).card) :=
    sum_le_sum fun i _ => Nat.sub_le_sub_left (card_le_card (subset_inter (source i) (sub i))) _
  have step : 2*regularError ρ B A + retainedGain ρ T Cᶜ A < 4*t*(ρ (A ∪ J) - ρ A) := by
    unfold retainedGain
    rw [mul_assoc 4]
    rw [mul_assoc 2 t] at bound
    omega
  obtain ⟨δ,gap⟩ := Nat.exists_eq_add_of_le (law.sub J A)
  have er := errorMeet law rows δ gap.symm
  have gn := gainMeet law δ gap.symm old keep
  rw [union_comm J A] at gap
  have := bounded (A ∪ J)
  have := bounded J
  have ds := law.mono (show A ⊆ A ∪ J from subset_union_left)
  have loss : 0 < ρ (A ∪ J) - ρ A := Nat.pos_of_mul_pos_left (by omega : 0 < 4*t*(ρ (A ∪ J) - ρ A))
  have inc := Nat.mul_le_mul_left (4*t) (show (n - ρ J) + (ρ (A ∪ J) - ρ A) ≤ n - ρ (J ∩ A) by omega)
  have low := Nat.mul_le_mul_right δ (by omega : n ≤ 2*m)
  have small : δ < 5*K := by
    have h := Nat.mul_lt_mul_of_pos_left (show (n - ρ J) + (ρ (A ∪ J) - ρ A) < 5*K by omega)
      (Nat.pos_of_mul_pos_right (lt_of_le_of_lt (Nat.zero_le _) step))
    have q := Nat.mul_le_mul_right (5*K) (show 4*t ≤ 2*m by omega)
    apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ m)
    linarith
  refine ⟨by omega,by omega,?_⟩
  linarith

end RotaHighGirth.Growing
