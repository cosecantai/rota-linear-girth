module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

public section

open Finset

namespace RotaSmallExcess

/-! All deficits are zero-indexed. Thus d k is the deficit of the first
remaining label after the first k labels have been put aside. -/

/-- Hall's condition, and hence a perfect matching, from the two half-degree bounds. -/
theorem denseMatching {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (A : X → Finset Y) (B : Y → Finset X)
    (inc : ∀ x y, y ∈ A x ↔ x ∈ B y) (size : Fintype.card X = Fintype.card Y)
    (left : ∀ x, Fintype.card X ≤ 2 * (A x).card)
    (right : ∀ y, Fintype.card X ≤ 2 * (B y).card) :
    ∃ f : X → Y, Function.Bijective f ∧ ∀ x, f x ∈ A x := by
  classical
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion A).card := by
    intro s
    by_cases h : 2 * s.card ≤ Fintype.card X
    · by_cases hs : s.Nonempty
      · obtain ⟨x, hx⟩ := hs
        have hu : A x ⊆ s.biUnion A := fun y hy => mem_biUnion.mpr ⟨x,hx,hy⟩
        have := card_le_card hu
        have := left x
        omega
      · simp [not_nonempty_iff_eq_empty.mp hs]
    · have he : s.biUnion A = univ := by
        apply eq_univ_of_forall
        intro y
        by_contra hy
        have sub : B y ⊆ sᶜ := by
          intro x hx
          exact mem_compl.mpr fun hxs => hy (mem_biUnion.mpr ⟨x,hxs,(inc x y).mpr hx⟩)
        have le := card_le_card sub
        rw [card_compl] at le
        have := right y
        have hbound := card_le_univ s
        omega
      rw [he, card_univ, ← size]
      exact card_le_univ s
  obtain ⟨f, hf, hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f, (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, size⟩, hm⟩

/-- Once a label misses at most 16q rows, all its placements can be made
in a single matching, with any pattern of at most k occupied cells on each side. -/
theorem extendOneLabel {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {n q k : ℕ} (hq : 50 * q ≤ n) (hk : 25 * k ≤ 4 * n)
    (size : Fintype.card X = Fintype.card Y) (freq : n ≤ Fintype.card X + 16 * q)
    (A : X → Finset Y) (B : Y → Finset X) (inc : ∀ x y, y ∈ A x ↔ x ∈ B y)
    (left : ∀ x, Fintype.card Y ≤ (A x).card + k)
    (right : ∀ y, Fintype.card X ≤ (B y).card + k) :
    ∃ f : X → Y, Function.Bijective f ∧ ∀ x, f x ∈ A x := by
  apply denseMatching A B inc size
  · intro x
    have := left x
    omega
  · intro y
    have := right y
    omega

/-- Every label after the initial floor(n/16) has deficit at most 16q. -/
theorem tailDeficit {n q : ℕ} (d : ℕ → ℕ) (mono : Antitone d)
    (total : ∑ i ∈ range (n+q), d i = q*n)
    {k : ℕ} (lo : n/16 ≤ k) (hi : k < n+q) : d k ≤ 16*q := by
  have small : (k+1) * d k ≤ q*n := by
    rw [← total]
    calc
      _ = ∑ _i ∈ range (k+1), d k := by simp
      _ ≤ ∑ i ∈ range (k+1), d i := sum_le_sum fun i hi' =>
        mono (Nat.le_of_lt_succ (mem_range.mp hi'))
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hi) (by intros; omega)
  by_contra! h
  have hkn : n < 16*(k+1) := by omega
  nlinarith [Nat.mul_le_mul_left (k+1) h, Nat.mul_le_mul_left q hkn.le]

/-- Discrete endpoint estimate for the two percent cutoff. -/
private theorem endpoint {n q K : ℕ} (hn : 0 < n) (hq : 50*q ≤ n)
    (hl : 4*n ≤ 25*(K+1+q)) (hu : 25*(K+q) ≤ 4*n) :
    2000*(q*n) + 1199*(K*(K+1)) < 398*n*(K+1+q) := by
  have h4 : 0 < n*n := Nat.mul_pos hn hn
  have e1 := Nat.mul_le_mul_right (K+1) (show 25*K + 25*q ≤ 4*n by omega)
  have e2 := Nat.mul_le_mul_left (show ℕ from 5154*n + 29975*q)
      (show 4*n ≤ 25*(K+1)+25*q by omega)
  have e3 := Nat.mul_le_mul_right n hq
  have e4 := Nat.mul_le_mul_right q hq
  nlinarith only [h4, e1, e2, e3, e4]

/-- A cutoff for two percent using integer sums only. No integral or
rounding assumptions are needed, including when q = 0. -/
theorem twoPercentCutoff {n q : ℕ} (hn : 0 < n) (hq : 50*q ≤ n)
    (d : ℕ → ℕ) (mono : Antitone d) (total : ∑ i ∈ range (n+q), d i = q*n) :
    ∃ k : ℕ, q ≤ k ∧ 25*k ≤ 4*n ∧ 1000*k ≤ 199*(n-(k-q)) ∧
      1000*(d k + (k-q)) ≤ 199*(n-(k-q)) := by
  let K := 4*n/25-q
  have hl : 4*n ≤ 25*(K+1+q) := by dsimp [K]; omega
  have hu : 25*(K+q) ≤ 4*n := by dsimp [K]; omega
  by_contra! h
  have bad (t : ℕ) (ht : t ≤ K) : 199*n ≤ 1000*d (q+t) + 1199*t := by
    have := h (q+t) (by omega) (by omega) (by omega)
    omega
  have first : q * (199*n) ≤ 1000 * ∑ i ∈ range q, d i := by
    rw [mul_sum]
    calc
      _ = ∑ _i ∈ range q, 199*n := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        have := mono (show i ≤ q from (mem_range.mp hi).le)
        have b := bad 0 (by omega)
        simp at b
        omega
  have next := sum_le_sum (s := range (K+1))
    (fun i hi => bad i (Nat.le_of_lt_succ (mem_range.mp hi)))
  rw [sum_const, card_range, Nat.nsmul_eq_mul, sum_add_distrib, ← mul_sum, ← mul_sum] at next
  have pref : ∑ i ∈ range (q+(K+1)), d i ≤ q*n := by
    rw [← total]
    exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)
  rw [sum_range_add] at pref
  have ser := sum_range_id_mul_two (K+1)
  rw [Nat.add_sub_cancel] at ser
  have last := endpoint hn hq hl hu
  nlinarith only [first, next, pref, ser, last]

/-- The shrinking balanced size stays large enough to match the two
neighbourhoods of the next deleted vertex. Here 1000D ≥ 801N, N=n-t.
Both neighbourhoods have size p and each vertex misses at most n-D
vertices of the opposite neighbourhood. -/
theorem eliminationMatching {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    {n t D : ℕ} (ht : 25*t ≤ 4*n) (hD : 801*(n-t) ≤ 1000*D)
    (hp : D ≤ Fintype.card X) (size : Fintype.card X = Fintype.card Y)
    (A : X → Finset Y) (B : Y → Finset X) (inc : ∀ x y, y ∈ A x ↔ x ∈ B y)
    (left : ∀ x, Fintype.card Y ≤ (A x).card + (n-D))
    (right : ∀ y, Fintype.card X ≤ (B y).card + (n-D)) :
    ∃ f : X → Y, Function.Bijective f ∧ ∀ x, f x ∈ A x := by
  apply denseMatching A B inc size
  · intro x
    have := left x
    omega
  · intro y
    have := right y
    omega

end RotaSmallExcess
