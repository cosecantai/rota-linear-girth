module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-!
# The intermediate and boundary cases of the partition tests

The array r counts the initial excess plus unmarked sparse occurrences.
The array i counts the additional intermediate requests. We truncate the
second contribution at min (y - k - L) J so that the same estimate works
through the boundary strip of width t, even when J is zero.
-/

@[expose] public section
namespace RotaHighGirth.Growing
open Finset

variable {n : ℕ}

/-- The per-column bounds and means in (5) and (6), the rounding bound on
J, and the numerical assumptions from (7) and the boundary strip. -/
structure Budget (k L J t δ z₀ zI : ℝ) (r i : Fin n → ℝ) : Prop where
  hk : 0 ≤ k
  hL : 0 ≤ L
  hJ : 0 ≤ J
  ht : 0 ≤ t
  hδ : 0 ≤ δ
  hz₀ : 0 ≤ z₀
  hzI : 0 ≤ zI
  rb : ∀ j, 0 ≤ r j ∧ r j ≤ L
  ib : ∀ j, 0 ≤ i j ∧ i j ≤ J
  rsum : ∑ j, r j = n*z₀
  isum : ∑ j, i j = n*zI
  round : δ*(J-1) ≤ zI
  first : δ*(k+L+1) ≤ z₀/8
  second : (t/n)*(k+L+J) ≤ z₀/8
  few : t/n ≤ δ
  strip : 2*δ*t ≤ z₀/4

namespace Budget

/-- Truncation at a retains at least the fraction a/b of the mean.
The alternative hypothesis permits a zero cap and a nonpositive target. -/
private theorem truncated {a b μ target : ℝ} {x : Fin n → ℝ}
    (hx : ∀ j, 0 ≤ x j ∧ x j ≤ b) (sum : ∑ j, x j = n*μ)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b ∨ target ≤ 0)
    (enough : target*b ≤ a*μ) :
    (n : ℝ)*target ≤ ∑ j, min a (x j) := by
  rcases hb with hb | ht
  · have col (j : Fin n) : a*x j ≤ min a (x j)*b := by
      rcases le_total a (x j) with h | h
      · rw [min_eq_left h]
        exact mul_le_mul_of_nonneg_left (hx j).2 ha
      rw [min_eq_right h, mul_comm a]
      exact mul_le_mul_of_nonneg_left hab (hx j).1
    have agg := sum_le_sum (s := univ) fun j _ => col j
    rw [← mul_sum, ← sum_mul, sum] at agg
    apply le_of_mul_le_mul_right _ hb
    linarith only [agg, mul_le_mul_of_nonneg_left enough (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · exact (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) ht).trans
      (sum_nonneg fun j _ => le_min ha (hx j).1)

variable {k L J t δ z₀ zI : ℝ} {r i : Fin n → ℝ}

/-- Derive the three cost estimates from the parameter choices, the
bounds on t and L, and the bound on k + L + J in (7). -/
theorem ofBounds {u : ℝ} (hn : 0 < n) (hu : u ≤ 1) (hk : 0 ≤ k)
    (hL : 0 ≤ L) (hJ : 0 ≤ J) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hz₀ : u/2 ≤ z₀) (hzI : 0 ≤ zI) (scale : δ*(k+1) ≤ u/16000000)
    (cap : L ≤ k+2010*(z₀+1)+1) (rows : t ≤ 1+2000*z₀) (few : t ≤ δ*n)
    (range : k+L+J ≤ u*n/1000000) (round : δ*(J-1) ≤ zI)
    (rb : ∀ j, 0 ≤ r j ∧ r j ≤ L) (ib : ∀ j, 0 ≤ i j ∧ i j ≤ J)
    (rsum : ∑ j, r j = n*z₀) (isum : ∑ j, i j = n*zI) :
    Budget k L J t δ z₀ zI r i := by
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn
  have du : δ ≤ u/16000000 := by linarith only [scale, mul_nonneg hδ hk]
  have nz : 0 ≤ z₀ := by linarith only [hδ,du,hz₀]
  have dz : δ*z₀ ≤ z₀/16000000 :=
    by linarith only [mul_le_mul_of_nonneg_right (show δ ≤ 1/16000000 by
      linarith only [du,hu]) nz]
  refine ⟨hk,hL,hJ,ht,hδ,nz,hzI,rb,ib,rsum,isum,round,?_,?_,(div_le_iff₀ hn').mpr few,?_⟩
  · linarith only [scale,du,hz₀,nz,dz,mul_le_mul_of_nonneg_left cap hδ]
  · have small : t*u ≤ 2002*z₀ := by
      linarith only [hz₀, mul_le_mul_of_nonneg_left hu nz,
        mul_le_mul_of_nonneg_right rows (show 0 ≤ u by linarith only [du,hδ])]
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ hn').mpr
    linarith only [mul_le_mul_of_nonneg_left range ht,
      mul_le_mul_of_nonneg_right small hn'.le,mul_nonneg nz hn'.le]
  · linarith only [du,hz₀,nz,dz,mul_le_mul_of_nonneg_left rows hδ]

/-- Total saving from girth for all intermediate sizes and the boundary strip. -/
theorem saving (h : Budget k L J t δ z₀ zI r i) {y : ℝ}
    (lo : 2*k < y) (hi : y ≤ k+L+J+t) :
    (δ+t/n)*n*y ≤ ∑ j, min (y-k) (r j+i j) := by
  have ht : 0 ≤ t/n := div_nonneg h.ht (Nat.cast_nonneg n)
  have hy : 0 ≤ y := by linarith only [h.hk, lo]
  have ha : 0 < y-k := by linarith only [h.hk, lo]
  rw [mul_comm (δ+t/n), mul_assoc]
  by_cases short : y-k ≤ L
  · have cost : (δ+t/n)*L ≤ z₀/4 := by
      linarith only [h.first, h.second, h.hδ, mul_nonneg h.hδ h.hk,
        mul_nonneg ht h.hk, mul_nonneg ht h.hJ]
    have enough : ((δ+t/n)*y)*L ≤ (y-k)*z₀ := by
      linarith only [mul_le_mul_of_nonneg_left cost hy,
        mul_nonneg (sub_nonneg.mpr lo.le) h.hz₀, mul_nonneg hy h.hz₀]
    refine (truncated h.rb h.rsum ha.le short (.inl (ha.trans_le short)) enough).trans ?_
    exact sum_le_sum fun j _ => min_le_min le_rfl (le_add_of_nonneg_right (h.ib j).1)
  let b := min (y-k-L) J
  have hb : 0 ≤ b := le_min (sub_nonneg.mpr (le_of_not_ge short)) h.hJ
  have bJ : b ≤ J := min_le_right ..
  have pos : 0 < J ∨ δ*(b-1) ≤ 0 := by
    rcases lt_or_ge 0 J with hJ|hJ
    · exact .inl hJ
    exact .inr (mul_nonpos_of_nonneg_of_nonpos h.hδ (by linarith only [bJ,hJ]))
  have enough : δ*(b-1)*J ≤ b*zI := by
    linarith only [mul_le_mul_of_nonneg_left h.round hb, mul_le_mul_of_nonneg_left bJ h.hδ]
  have lower := truncated h.ib h.isum hb bJ pos enough
  have range : y-k-L-t ≤ b :=
    le_min (sub_le_self _ h.ht) (by linarith only [hi])
  have cost : (δ+t/n)*y ≤ z₀ + δ*(b-1) := by
    linarith only [h.first, h.second, h.strip, h.hz₀,
      mul_le_mul_of_nonneg_right h.few h.ht, mul_le_mul_of_nonneg_left hi ht,
      mul_le_mul_of_nonneg_left range h.hδ]
  calc
    _ ≤ (n:ℝ)*(z₀ + δ*(b-1)) := mul_le_mul_of_nonneg_left cost (Nat.cast_nonneg n)
    _ ≤ ∑ j, (r j + min b (i j)) := by
      rw [mul_add, sum_add_distrib, h.rsum]
      exact add_le_add_right lower _
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      refine le_min ?_ (add_le_add le_rfl (min_le_right ..))
      have := (min_le_left b (i j)).trans (show b ≤ y-k-L from min_le_left ..)
      linarith only [this, (h.rb j).2]

/-- The corresponding bound on summed column deficiencies. -/
theorem deficiency (h : Budget k L J t δ z₀ zI r i) {y : ℝ}
    (lo : 2*k < y) (hi : y ≤ k+L+J+t) {d : Fin n → ℝ}
    (col : ∀ j, d j ≤ max k (y-(r j+i j))) :
    ∑ j, d j ≤ (1-δ-t/n)*n*y := by
  have step (j : Fin n) : d j + min (y-k) (r j+i j) ≤ y := by
    rcases le_max_iff.mp (col j) with h₁|h₂
    · linarith only [h₁, min_le_left (y-k) (r j+i j)]
    linarith only [h₂, min_le_right (y-k) (r j+i j)]
  have agg := sum_le_sum (s := univ) fun j _ => step j
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at agg
  linarith only [agg, h.saving lo hi]

/-- Natural-count form of the matroid partition inequality. Truncation
of the natural subtraction in the girth estimate is harmless. -/
theorem partition {k L J t y m : ℕ} {r i d : Fin n → ℕ}
    (h : Budget k L J t δ z₀ zI (fun j => r j) (fun j => i j))
    (lo : 2*k < y) (hi : y ≤ k+L+J+t)
    (col : ∀ j, d j ≤ max k (y-(r j+i j)))
    (supply : (1-δ-(t:ℝ)/n)*n*y ≤ m) :
    ∑ j, d j ≤ m := by
  have step (j : Fin n) : (d j : ℝ) ≤ max (k:ℝ) ((y:ℝ)-(r j+i j : ℝ)) := by
    by_cases small : d j ≤ k
    · exact le_max_of_le_left (by exact_mod_cast small)
    have bound : d j + (r j+i j) ≤ y := by
      have := col j
      omega
    exact le_max_of_le_right (le_sub_iff_add_le.mpr (by exact_mod_cast bound))
  have total := (h.deficiency (y := y) (d := fun j => d j)
    (by exact_mod_cast lo) (by exact_mod_cast hi) step).trans supply
  exact_mod_cast total

end Budget
end RotaHighGirth.Growing
