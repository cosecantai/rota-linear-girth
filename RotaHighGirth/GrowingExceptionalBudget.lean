module

public import RotaHighGirth.GrowingExceptionalData

/-! Numerical assembly for projected, sparse and intermediate counts. -/

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k b : ℕ}
variable {B : Fin n → Finset E} {H T W Y G : Finset E} {X : Finset (Fin n)} {i₀ : Fin n}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

namespace ExceptionalData

theorem sizePos (h : ExceptionalData M B H T W Y X i₀ k b) : 0 < n := by
  have := h.pos
  have := h.large
  have : b ≤ b*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

theorem save (h : ExceptionalData M B H T W Y X i₀ k b) :
    ((b:ℝ)/n+(X.card:ℝ)/n)*n ≤ ((100*b:ℕ):ℝ) := by
  have hn : (n:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr h.sizePos)
  rw [← add_div, div_mul_cancel₀ _ hn]
  exact_mod_cast (show b + X.card ≤ 100*b by have := h.few; omega)

theorem lowerSupply (h : ExceptionalData M B H T W Y X i₀ k b)
    {R : Fin n → Finset E} (step : ∀ e ∈ H, freq B e ≤ freq R e + X.card)
    (e : E) (he : e ∈ H) :
    (1-(b:ℝ)/n-(X.card:ℝ)/n)*n ≤ freq R e := by
  have hn : (n:ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr h.sizePos)
  rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ hn, div_mul_cancel₀ _ hn]
  have le : n ≤ freq R e + X.card + b := by have := h.often e he; have := step e he; omega
  have le' : (n:ℝ) ≤ (freq R e:ℝ) + X.card + b := by exact_mod_cast le
  linarith

theorem requestCap (h : ExceptionalData M B H T W Y X i₀ k b) (I : ℕ) :
    I ≤ b*(I/b+1) :=
  (Nat.lt_mul_div_succ _ h.pos).le

theorem sparseCap (h : ExceptionalData M B H T W Y X i₀ k b) (S : ℕ) :
    8*S ≤ n*(8*S/n+1) :=
  (Nat.lt_mul_div_succ _ h.sizePos).le

/-- Accounting for the special row and for the other exceptional rows. -/
theorem sparseBounds (h : ExceptionalData M B H T W Y X i₀ k b)
    (rk : M.eRank = n) (p : Reservation M B G O L)
    (drop : M.eRk H ≤ M.eRk G + k) (width : n - rank M G ≤ 3*(b*(k+1)))
    (kept : Y ⊆ (taken L i₀).image (fun j => O j i₀)) :
    10^8*(b*(k+1)) ≤ sparseTotal B H T O L + k ∧
    n*(X.card-1) ≤ 2000*sparseTotal B H T O L := by
  let A (i : Fin n) := unplaced B O L i \ (H ∪ T)
  let D (i : Fin n) := (taken L i).image (fun j => O j i)
  constructor
  · have few : (W ∩ D i₀).card ≤ k := p.loss rk h.ground drop i₀ h.base kept h.free
    have sub : W \ D i₀ ⊆ A i₀ := by
      intro e he
      obtain ⟨hw,hd⟩ := mem_sdiff.mp he
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h.pool hw,hd⟩,
        fun hx => (mem_union.mp hx).elim (disjoint_right.mp h.outside hw)
          (disjoint_right.mp h.noInter hw)⟩
    have bd : (W \ D i₀).card ≤ sparseTotal B H T O L :=
      (card_le_card sub).trans (single_le_sum (f := fun i => (A i).card)
        (fun _ _ => Nat.zero_le _) (mem_univ _))
    have eq := card_sdiff_add_card_inter W (D i₀)
    have size := h.many
    omega
  · have each (i : Fin n) (hi : i ∈ X.erase i₀) : n ≤ 2000*(A i).card := by
      have ex := h.exceptional i (mem_erase.mp hi).2 (mem_erase.mp hi).1
      have upper : (B i \ (H ∪ T)).card ≤ (A i).card + (D i).card := by
        apply le_trans _ (card_union_le _ _)
        apply card_le_card
        intro e he
        obtain ⟨he,ht⟩ := mem_sdiff.mp he
        by_cases hd : e ∈ D i
        · exact mem_union_right _ hd
        exact mem_union_left _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨he,hd⟩,ht⟩)
      have bd : (D i).card ≤ n - rank M G := card_image_le.trans_eq (p.rowSize i)
      have := h.large
      omega
    have s := sum_le_sum each
    rw [sum_const, card_erase_of_mem h.special, Nat.nsmul_eq_mul, mul_comm, ← mul_sum] at s
    exact s.trans (Nat.mul_le_mul_left _ (sum_le_sum_of_subset (subset_univ _)))

theorem cap (h : ExceptionalData M B H T W Y X i₀ k b)
    (sizes : ∀ i, (B i).card = n) (p : Reservation M B G O L) (sub : G ⊆ H)
    (width : n - rank M G ≤ 3*(b*(k+1))) :
    n - rank M G + T.card + X.card + (8*sparseTotal B H T O L/n + 1) ≤ n/100 := by
  have cost := (p.excessSplit sub sizes h.apart).trans_le h.total
  have a := h.thin
  have t := h.few
  have u := h.large
  have bb : b ≤ b*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have high : 8*sparseTotal B H T O L ≤ n*b := by
    have le := Nat.mul_le_mul_left b u
    rw [← mul_assoc, mul_comm b, mul_assoc, mul_comm b n] at le
    rw [mul_assoc 2 b] at cost
    omega
  have bc : 8*sparseTotal B H T O L/n ≤ b := by
    apply Nat.le_of_mul_le_mul_left _ h.sizePos
    exact (Nat.mul_div_le _ _).trans high
  have := h.pos
  omega

/-- Clearing denominators for the column bounds. The floor in l is safe
because the left hand side is integral. -/
private theorem packed {P Q : Fin n → ℕ} {S R t : ℕ} (hn : 0 < n)
    (size : R = (∑ j, P j) + S) (few : n*(t-1) ≤ 2000*S)
    (pcap : ∀ j, n*P j ≤ (∑ l, P l) + n*k) (qcap : ∀ j, Q j ≤ t + (8*S/n+1))
    (j : Fin n) : P j + Q j ≤ k + 2 + 2008*R/n := by
  have nt : n*t ≤ 2000*S + n := by
    have h := Nat.mul_le_mul_left n (show t ≤ t-1+1 by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    omega
  have qs := Nat.mul_le_mul_left n (qcap j)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at qs
  have frac : n*(8*S/n) ≤ 8*S := Nat.mul_div_le _ _
  have strict : 2008*R < n*(2008*R/n+1) := Nat.lt_mul_div_succ _ hn
  rw [Nat.mul_add, Nat.mul_one] at strict
  have upper := pcap j
  apply Nat.le_of_lt_succ
  apply Nat.lt_of_mul_lt_mul_left (a := n)
  rw [Nat.mul_add, Nat.mul_succ, Nat.mul_add, Nat.mul_add, Nat.mul_two]
  omega

private theorem budgetCore (h : ExceptionalData M B H T W Y X i₀ k b)
    {r i : Fin n → ℕ} {R I : ℕ}
    (rs : (∑ j, r j) = R) (isum : (∑ j, i j) = I)
    (rb : ∀ j, r j ≤ k+2+2008*R/n) (ib : ∀ j, i j ≤ I/b+1)
    (minR : 10^8*(b*(k+1)) ≤ R + k) (ex : n*(X.card-1) ≤ 2000*R)
    (cost : R+I ≤ 2*b*(b*(k+1))) :
    ∃ (l : ℕ) (z₀ zI : ℝ),
      Budget k l (I/b+1:ℕ) X.card ((b:ℝ)/n) z₀ zI
        (fun j => r j) (fun j => i j) := by
  let l := k + 2 + 2008*R/n
  let A := b*(k+1)
  let u := ((10^8*A : ℕ):ℝ)/n
  have hn : (0:ℝ) < n := Nat.cast_pos.mpr h.sizePos
  have bb : b ≤ A := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have ka := h.deficitBound
  have ap := h.pos.trans bb
  have large : 2*10^8*A ≤ n := h.large
  have huge : 2008*R ≤ n*b := by
    have le := Nat.mul_le_mul_left b large
    rw [← mul_assoc, mul_comm b, mul_assoc, mul_comm b n] at le
    rw [mul_assoc 2 b] at cost
    change R+I ≤ 2*(b*A) at cost
    omega
  have bound : 2008*R/n ≤ b :=
    Nat.le_of_mul_le_mul_left ((Nat.mul_div_le _ _).trans huge) h.sizePos
  have requests : I/b ≤ 2*A := by
    apply Nat.le_of_mul_le_mul_left _ h.pos
    apply (Nat.mul_div_le ..).trans
    rw [← mul_assoc, mul_comm b 2]
    exact (Nat.le_add_left ..).trans cost
  have range : k + l + (I/b+1) ≤ 100*A := by unfold l; omega
  have min : 10^8*A ≤ 2*R := by
    change 10^8*A ≤ R+k at minR
    omega
  have hu : u ≤ 1 := by
    apply (div_le_one hn).mpr
    exact_mod_cast (show 10^8*A ≤ n by omega)
  refine ⟨l,(R:ℝ)/n,(I:ℝ)/n,
    Budget.ofBounds (u := u) h.sizePos hu (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by positivity) ?_ (by positivity)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_⟩
  · have le : ((10^8*A:ℕ):ℝ) ≤ 2*R := by exact_mod_cast min
    unfold u
    rw [div_right_comm, div_le_div_iff_of_pos_right hn]
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 2), mul_comm (↑R:ℝ) 2]
    exact le
  · unfold u A
    rw [div_mul_eq_mul_div, div_right_comm, div_le_div_iff_of_pos_right hn]
    push_cast
    have : 0 ≤ (b:ℝ)*(k+1) := by positivity
    linarith only [this]
  · have le : (↑(2008*R/n):ℝ) ≤ 2008*((R:ℝ)/n) := by
      rw [← mul_div_assoc, le_div_iff₀ hn, mul_comm]
      exact_mod_cast (Nat.mul_div_le (2008*R) n)
    unfold l
    push_cast
    linarith only [le, div_nonneg (Nat.cast_nonneg R) hn.le]
  · have le : n*X.card ≤ n + 2000*R := by
      have bnd := Nat.mul_le_mul_left n (show X.card ≤ X.card-1+1 by omega)
      rw [Nat.mul_add, Nat.mul_one] at bnd
      omega
    rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ hn]
    have le' : (n:ℝ)*X.card ≤ n + 2000*R := by exact_mod_cast le
    linarith only [le']
  · rw [div_mul_cancel₀ _ hn.ne']
    exact_mod_cast h.few
  · unfold u
    rw [div_mul_cancel₀ _ hn.ne', le_div_iff₀ (by norm_num : (0:ℝ) < 1000000)]
    exact_mod_cast (show (k + l + (I/b+1))*1000000 ≤ 10^8*A by omega)
  · rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
      div_mul_eq_mul_div, div_le_div_iff_of_pos_right hn]
    exact_mod_cast (Nat.mul_div_le I b)
  · exact fun j => ⟨Nat.cast_nonneg _, by exact_mod_cast rb j⟩
  · exact fun j => ⟨Nat.cast_nonneg _, by exact_mod_cast ib j⟩
  · rw [← Nat.cast_sum, rs, mul_div_cancel₀ _ hn.ne']
  · rw [← Nat.cast_sum, isum, mul_div_cancel₀ _ hn.ne']

/-- Once the actual column assignment has the two totals and the two caps,
all numerical hypotheses of the deletion budget hold. -/
theorem budget (h : ExceptionalData M B H T W Y X i₀ k b)
    (rk : M.eRank = n) (sizes : ∀ i, (B i).card = n)
    (p : Reservation M B G O L) (sub : G ⊆ H)
    (few : (H \ G).card ≤ k) (drop : M.eRk H ≤ M.eRk G + k) (width : n - rank M G ≤ 3*(b*(k+1)))
    (kept : Y ⊆ (taken L i₀).image (fun j => O j i₀))
    (Q I : Fin n → ℕ) (qs : (∑ j, Q j) = sparseTotal B H T O L)
    (isum : (∑ j, I j) = intermediateTotal B T O L)
    (qc : ∀ j, Q j ≤ X.card + (8*sparseTotal B H T O L/n+1))
    (ic : ∀ j, I j ≤ intermediateTotal B T O L/b+1) :
    ∃ (l : ℕ) (z₀ zI : ℝ),
      Budget k l (intermediateTotal B T O L/b+1:ℕ) X.card ((b:ℝ)/n) z₀ zI
        (fun j => (↑(projectedExcess H O L j + Q j) : ℝ)) (fun j => (↑(I j) : ℝ)) := by
  let R := (∑ j, projectedExcess H O L j) + sparseTotal B H T O L
  have sum : (∑ j, (projectedExcess H O L j + Q j)) = R := by
    rw [sum_add_distrib, qs]
  have lo : sparseTotal B H T O L ≤ R := Nat.le_add_left _ _
  obtain ⟨minR, ex⟩ := h.sparseBounds rk p drop width kept
  apply h.budgetCore sum isum _ ic (minR.trans (Nat.add_le_add_right lo _))
    (ex.trans (Nat.mul_le_mul_left _ lo)) ((p.excessSplit sub sizes h.apart).trans_le h.total)
  exact packed h.sizePos rfl ex (p.excessMean sub few) qc

end ExceptionalData
end RotaHighGirth.Growing
