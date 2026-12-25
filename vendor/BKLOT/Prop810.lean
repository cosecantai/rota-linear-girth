/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.Hall.Finite
public import Mathlib.Combinatorics.Hall.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Fintype.Prod
public import BKLOT.Reserve

/-!
# Spanning subgraphs with prescribed degrees (Proposition 8.10 of BKLOT)

Let `r` be a relation between two finite sets `A`, `B` of size `N` in which every vertex is related
to at least `D` vertices of the other side, and let `n` be prescribed degrees between `lo` and `hi`
with `∑_A n = ∑_B n`. If `(N - D) hi ≤ D lo` and `D lo` exceeds `(N - D) hi + 2 hi² + 2 hi`, then
there is a set of pairs `E ⊆ r` with exactly `n v` pairs at every vertex `v`.

The paper uses the max-flow min-cut theorem. We first find a *multigraph* with the prescribed
degrees, by Hall's theorem applied to `n a` copies of every `a ∈ A` and `n b` copies of every
`b ∈ B`; then we remove the multiple edges one by one: if `ab` has multiplicity at least two, the
density gives an edge `a'b'` with `ab'`, `a'b` related and unused, and replacing `ab, a'b'` by
`ab', a'b` lowers `∑ m²`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [DecidableEq W]

/-- A multigraph between `A` and `B` along `r` with degrees `n`. -/
structure IsBMult (A B : Finset W) (r : W → W → Prop) (n : W → ℕ) (m : W → W → ℕ) : Prop where
  supp : ∀ a b, 0 < m a b → a ∈ A ∧ b ∈ B ∧ r a b
  row : ∀ a ∈ A, ∑ b ∈ B, m a b = n a
  col : ∀ b ∈ B, ∑ a ∈ A, m a b = n b

variable {A B : Finset W} {r : W → W → Prop} [DecidableRel r] {n : W → ℕ} {m : W → W → ℕ}

/-- The potential `∑ m²`. -/
def pot2 (A B : Finset W) (m : W → W → ℕ) : ℕ := ∑ a ∈ A, ∑ b ∈ B, m a b ^ 2

theorem IsBMult.zero_of_not_mem (hm : IsBMult A B r n m) {a b : W} (h : a ∉ A ∨ b ∉ B) :
    m a b = 0 := by
  by_contra h0
  obtain ⟨ha, hb, -⟩ := hm.supp a b (Nat.pos_of_ne_zero h0)
  rcases h with h | h
  · exact h ha
  · exact h hb

/-- The multigraph of `ab` with multiplicity at least two has a swap partner. -/
theorem IsBMult.exists_swap (hm : IsBMult A B r n m) {N D lo hi : ℕ}
    (hA : #A = N) (hB : #B = N)
    (hdA : ∀ a ∈ A, D ≤ #(B.filter fun b => r a b))
    (hdB : ∀ b ∈ B, D ≤ #(A.filter fun a => r a b))
    (hlo : ∀ v ∈ A ∪ B, lo ≤ n v) (hhi : ∀ v ∈ A ∪ B, n v ≤ hi)
    (hroom : (N - D) * hi + 2 * hi ^ 2 + 2 * hi < D * lo)
    {a b : W} (h2 : 2 ≤ m a b) :
    ∃ a' ∈ A, ∃ b' ∈ B, a' ≠ a ∧ b' ≠ b ∧ r a b' ∧ r a' b ∧ 0 < m a' b' ∧
      m a b' = 0 ∧ m a' b = 0 := by
  classical
  obtain ⟨ha, hb, -⟩ := hm.supp a b (by omega)
  set Nb := A.filter fun a' => r a' b
  set Na := B.filter fun b' => r a b'
  -- the edges between `Nb` and `Na`
  set S1 := ∑ a' ∈ Nb, ∑ b' ∈ Na, m a' b'
  have hS1 : D * lo ≤ S1 + (N - D) * hi := by
    have h1 : ∑ a' ∈ Nb, n a' = S1 + ∑ a' ∈ Nb, ∑ b' ∈ B \ Na, m a' b' := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun a' ha' => ?_
      rw [← hm.row a' (mem_filter.1 ha').1, ← sum_sdiff (filter_subset (fun b' => r a b') B),
        add_comm]
    have h2 : ∑ a' ∈ Nb, ∑ b' ∈ B \ Na, m a' b' ≤ ∑ b' ∈ B \ Na, n b' := by
      rw [sum_comm]
      refine sum_le_sum fun b' hb' => ?_
      rw [← hm.col b' (mem_sdiff.1 hb').1]
      exact sum_le_sum_of_subset (filter_subset _ A)
    have h3 : D * lo ≤ ∑ a' ∈ Nb, n a' := by
      calc D * lo ≤ #Nb * lo := Nat.mul_le_mul_right _ (hdB b hb)
        _ = ∑ _a' ∈ Nb, lo := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ a' ∈ Nb, n a' := sum_le_sum fun a' ha' =>
            hlo a' (mem_union_left _ (mem_filter.1 ha').1)
    have h4 : ∑ b' ∈ B \ Na, n b' ≤ (N - D) * hi := by
      calc ∑ b' ∈ B \ Na, n b' ≤ ∑ _b' ∈ B \ Na, hi :=
            sum_le_sum fun b' hb' => hhi b' (mem_union_right _ (mem_sdiff.1 hb').1)
        _ = #(B \ Na) * hi := by rw [sum_const, smul_eq_mul]
        _ ≤ (N - D) * hi := by
            refine Nat.mul_le_mul_right _ ?_
            rw [card_sdiff_of_subset (filter_subset _ B), hB]
            have := hdA a ha
            omega
    omega
  by_contra hcon
  push Not at hcon
  -- every edge counted in `S1` is bad
  have hbad : ∀ a' ∈ Nb, ∀ b' ∈ Na, 0 < m a' b' →
      a' = a ∨ b' = b ∨ 0 < m a b' ∨ 0 < m a' b := by
    intro a' ha' b' hb' hpos
    by_contra h
    push Not at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact hcon a' (mem_filter.1 ha').1 b' (mem_filter.1 hb').1 h1 h2 (mem_filter.1 hb').2
      (mem_filter.1 ha').2 hpos (Nat.eq_zero_of_le_zero h3) (Nat.eq_zero_of_le_zero h4)
  -- each of the four bad sums is small
  have hrow : ∀ a' ∈ A, ∑ b' ∈ Na, m a' b' ≤ n a' := fun a' ha' => by
    rw [← hm.row a' ha']; exact sum_le_sum_of_subset (filter_subset _ B)
  have hcol : ∀ b' ∈ B, ∑ a' ∈ Nb, m a' b' ≤ n b' := fun b' hb' => by
    rw [← hm.col b' hb']; exact sum_le_sum_of_subset (filter_subset _ A)
  have hcntA : #(B.filter fun b' => 0 < m a b') ≤ n a := by
    rw [← hm.row a ha, card_eq_sum_ones, sum_filter]
    exact sum_le_sum fun b' _ => by split_ifs with h <;> omega
  have hcntB : #(A.filter fun a' => 0 < m a' b) ≤ n b := by
    rw [← hm.col b hb, card_eq_sum_ones, sum_filter]
    exact sum_le_sum fun a' _ => by split_ifs with h <;> omega
  have hna := hhi a (mem_union_left _ ha)
  have hnb := hhi b (mem_union_right _ hb)
  have T1 : ∑ a' ∈ Nb, ∑ b' ∈ Na, (if a' = a then m a' b' else 0) ≤ hi := by
    calc ∑ a' ∈ Nb, ∑ b' ∈ Na, (if a' = a then m a' b' else 0)
        = ∑ a' ∈ Nb, (if a' = a then ∑ b' ∈ Na, m a' b' else 0) :=
          sum_congr rfl fun a' _ => by split_ifs <;> simp
      _ ≤ ∑ b' ∈ Na, m a b' := by rw [sum_ite_eq']; split_ifs <;> simp
      _ ≤ n a := hrow a ha
      _ ≤ hi := hna
  have T2 : ∑ a' ∈ Nb, ∑ b' ∈ Na, (if b' = b then m a' b' else 0) ≤ hi := by
    calc ∑ a' ∈ Nb, ∑ b' ∈ Na, (if b' = b then m a' b' else 0)
        ≤ ∑ a' ∈ Nb, m a' b := sum_le_sum fun a' _ => by rw [sum_ite_eq']; split_ifs <;> simp
      _ ≤ n b := hcol b hb
      _ ≤ hi := hnb
  have T3 : ∑ a' ∈ Nb, ∑ b' ∈ Na, (if 0 < m a b' then m a' b' else 0) ≤ hi ^ 2 := by
    calc ∑ a' ∈ Nb, ∑ b' ∈ Na, (if 0 < m a b' then m a' b' else 0)
        = ∑ b' ∈ Na, ∑ a' ∈ Nb, (if 0 < m a b' then m a' b' else 0) := sum_comm
      _ ≤ ∑ b' ∈ B, (if 0 < m a b' then n b' else 0) := by
          refine (sum_le_sum_of_subset (filter_subset _ B)).trans' (sum_le_sum fun b' hb' => ?_)
          split_ifs
          · exact hcol b' (mem_filter.1 hb').1
          · simp
      _ = ∑ b' ∈ B.filter (fun b' => 0 < m a b'), n b' := (sum_filter _ _).symm
      _ ≤ ∑ _b' ∈ B.filter (fun b' => 0 < m a b'), hi :=
          sum_le_sum fun b' hb' => hhi b' (mem_union_right _ (mem_filter.1 hb').1)
      _ = #(B.filter fun b' => 0 < m a b') * hi := by rw [sum_const, smul_eq_mul]
      _ ≤ hi * hi := Nat.mul_le_mul_right _ (hcntA.trans hna)
      _ = hi ^ 2 := (sq hi).symm
  have T4 : ∑ a' ∈ Nb, ∑ b' ∈ Na, (if 0 < m a' b then m a' b' else 0) ≤ hi ^ 2 := by
    calc ∑ a' ∈ Nb, ∑ b' ∈ Na, (if 0 < m a' b then m a' b' else 0)
        ≤ ∑ a' ∈ A, (if 0 < m a' b then n a' else 0) := by
          refine (sum_le_sum_of_subset (filter_subset _ A)).trans' (sum_le_sum fun a' ha' => ?_)
          split_ifs
          · exact hrow a' (mem_filter.1 ha').1
          · simp
      _ = ∑ a' ∈ A.filter (fun a' => 0 < m a' b), n a' := (sum_filter _ _).symm
      _ ≤ ∑ _a' ∈ A.filter (fun a' => 0 < m a' b), hi :=
          sum_le_sum fun a' ha' => hhi a' (mem_union_left _ (mem_filter.1 ha').1)
      _ = #(A.filter fun a' => 0 < m a' b) * hi := by rw [sum_const, smul_eq_mul]
      _ ≤ hi * hi := Nat.mul_le_mul_right _ (hcntB.trans hnb)
      _ = hi ^ 2 := (sq hi).symm
  have hle : S1 ≤ ∑ a' ∈ Nb, ∑ b' ∈ Na, ((if a' = a then m a' b' else 0) +
      (if b' = b then m a' b' else 0) + (if 0 < m a b' then m a' b' else 0) +
      (if 0 < m a' b then m a' b' else 0)) := by
    refine sum_le_sum fun a' ha' => sum_le_sum fun b' hb' => ?_
    rcases Nat.eq_zero_or_pos (m a' b') with h0 | hpos
    · rw [h0]; exact Nat.zero_le _
    · rcases hbad a' ha' b' hb' hpos with h | h | h | h <;> split_ifs <;>
        first | omega | tauto
  simp only [sum_add_distrib] at hle
  omega

/-- **Removing the multiple edges.** A multigraph with the prescribed degrees can be replaced by a
simple one. -/
theorem exists_simple_of_bmult {N D lo hi : ℕ} (hA : #A = N) (hB : #B = N)
    (hdA : ∀ a ∈ A, D ≤ #(B.filter fun b => r a b))
    (hdB : ∀ b ∈ B, D ≤ #(A.filter fun a => r a b))
    (hlo : ∀ v ∈ A ∪ B, lo ≤ n v) (hhi : ∀ v ∈ A ∪ B, n v ≤ hi)
    (hroom : (N - D) * hi + 2 * hi ^ 2 + 2 * hi < D * lo) :
    ∀ m : W → W → ℕ, IsBMult A B r n m → ∃ m' : W → W → ℕ, IsBMult A B r n m' ∧
      ∀ a b, m' a b ≤ 1 := by
  classical
  intro m
  induction hP : pot2 A B m using Nat.strong_induction_on generalizing m with
  | _ P ih =>
    intro hm
    by_cases hall : ∀ a b, m a b ≤ 1
    · exact ⟨m, hm, hall⟩
    push Not at hall
    obtain ⟨a, b, h2⟩ := hall
    obtain ⟨ha, hb, -⟩ := hm.supp a b (by omega)
    obtain ⟨a', ha', b', hb', hne1, hne2, hrab', hra'b, hpos, h0, h0'⟩ :=
      hm.exists_swap hA hB hdA hdB hlo hhi hroom (a := a) (b := b) (by omega)
    -- the swapped multigraph
    set m' : W → W → ℕ := fun x y =>
      if x = a ∧ y = b then m x y - 1 else if x = a' ∧ y = b' then m x y - 1
      else if x = a ∧ y = b' then m x y + 1 else if x = a' ∧ y = b then m x y + 1
      else m x y with hm'
    have h1 : 1 ≤ m a b := by omega
    have key : ∀ x y, (m' x y : ℤ) = m x y - (if x = a ∧ y = b then 1 else 0) -
        (if x = a' ∧ y = b' then 1 else 0) + (if x = a ∧ y = b' then 1 else 0) +
        (if x = a' ∧ y = b then 1 else 0) := by
      intro x y
      simp only [hm']
      by_cases hxa : x = a <;> by_cases hxa' : x = a' <;> by_cases hyb : y = b <;>
        by_cases hyb' : y = b' <;> simp_all <;> omega
    have key2 : ∀ x y, ((m' x y : ℤ)) ^ 2 = (m x y : ℤ) ^ 2 +
        (if x = a ∧ y = b then 1 - 2 * (m a b : ℤ) else 0) +
        (if x = a' ∧ y = b' then 1 - 2 * (m a' b' : ℤ) else 0) +
        (if x = a ∧ y = b' then 1 else 0) + (if x = a' ∧ y = b then 1 else 0) := by
      intro x y
      simp only [hm']
      by_cases hxa : x = a <;> by_cases hxa' : x = a' <;> by_cases hyb : y = b <;>
        by_cases hyb' : y = b' <;> simp_all <;> push_cast [Nat.cast_sub h1, Nat.cast_sub hpos] <;>
        ring
    have hrowI : ∀ (x a₀ b₀ : W) (c : ℤ), b₀ ∈ B →
        ∑ y ∈ B, (if x = a₀ ∧ y = b₀ then c else 0) = if x = a₀ then c else 0 := by
      intro x a₀ b₀ c hb₀
      by_cases hx : x = a₀ <;> simp [hx, hb₀]
    have hcolI : ∀ (y a₀ b₀ : W) (c : ℤ), a₀ ∈ A →
        ∑ x ∈ A, (if x = a₀ ∧ y = b₀ then c else 0) = if y = b₀ then c else 0 := by
      intro y a₀ b₀ c ha₀
      by_cases hy : y = b₀ <;> simp [hy, ha₀]
    have hm'm : IsBMult A B r n m' := by
      refine ⟨fun x y hxy => ?_, fun x hx => ?_, fun y hy => ?_⟩
      · simp only [hm'] at hxy
        split_ifs at hxy with c1 c2 c3 c4
        · obtain ⟨rfl, rfl⟩ := c1; exact hm.supp _ _ (by omega)
        · obtain ⟨rfl, rfl⟩ := c2; exact hm.supp _ _ hpos
        · obtain ⟨rfl, rfl⟩ := c3; exact ⟨ha, hb', hrab'⟩
        · obtain ⟨rfl, rfl⟩ := c4; exact ⟨ha', hb, hra'b⟩
        · exact hm.supp _ _ hxy
      · have : (∑ y ∈ B, m' x y : ℤ) = ∑ y ∈ B, m x y := by
          push_cast
          rw [sum_congr rfl fun y _ => key x y]
          simp only [sum_add_distrib, sum_sub_distrib, hrowI _ _ _ _ hb, hrowI _ _ _ _ hb']
          ring
        rw [← hm.row x hx]
        exact_mod_cast this
      · have : (∑ x ∈ A, m' x y : ℤ) = ∑ x ∈ A, m x y := by
          push_cast
          rw [sum_congr rfl fun x _ => key x y]
          simp only [sum_add_distrib, sum_sub_distrib, hcolI _ _ _ _ ha, hcolI _ _ _ _ ha']
          ring
        rw [← hm.col y hy]
        exact_mod_cast this
    have hpot : pot2 A B m' < P := by
      rw [← hP]
      have : (pot2 A B m' : ℤ) + 2 * (m a b : ℤ) + 2 * (m a' b' : ℤ) = pot2 A B m + 4 := by
        have hdouble : ∀ (a₀ b₀ : W) (c : ℤ), a₀ ∈ A → b₀ ∈ B →
            ∑ x ∈ A, ∑ y ∈ B, (if x = a₀ ∧ y = b₀ then c else 0) = c := by
          intro a₀ b₀ c ha₀ hb₀
          rw [sum_congr rfl fun x _ => hrowI x a₀ b₀ c hb₀]
          simp [ha₀]
        unfold pot2
        push_cast
        rw [sum_congr rfl fun x _ => sum_congr rfl fun y _ => key2 x y]
        simp only [sum_add_distrib, hdouble _ _ _ ha hb, hdouble _ _ _ ha' hb',
          hdouble _ _ _ ha hb', hdouble _ _ _ ha' hb]
        ring
      omega
    obtain ⟨m'', hm'', hle⟩ := ih _ hpot m' rfl hm'm
    exact ⟨m'', hm'', hle⟩

/-- **Hall's theorem on the copies**: a multigraph with the prescribed degrees. -/
theorem exists_bmult {N D lo hi : ℕ} (hA : #A = N) (hB : #B = N)
    (hdA : ∀ a ∈ A, D ≤ #(B.filter fun b => r a b))
    (hdB : ∀ b ∈ B, D ≤ #(A.filter fun a => r a b))
    (hlo : ∀ v ∈ A ∪ B, lo ≤ n v) (hhi : ∀ v ∈ A ∪ B, n v ≤ hi)
    (hsum : ∑ a ∈ A, n a = ∑ b ∈ B, n b)
    (hHall : (N - D) * hi ≤ D * lo) :
    ∃ m : W → W → ℕ, IsBMult A B r n m := by
  classical
  set L : Finset (Σ _ : W, ℕ) := A.sigma fun a => range (n a) with hL
  set R : Finset (Σ _ : W, ℕ) := B.sigma fun b => range (n b) with hR
  have hcardL : #L = ∑ a ∈ A, n a := by simp [hL, card_sigma]
  have hcardR : #R = ∑ b ∈ B, n b := by simp [hR, card_sigma]
  have hfib : ∀ (X : Finset W) (Y : Finset W) (nn : W → ℕ), X ⊆ Y →
      #((Y.sigma fun a => range (nn a)).filter fun p => p.1 ∈ X) = ∑ a ∈ X, nn a := by
    intro X Y nn hXY
    rw [show ((Y.sigma fun a => range (nn a)).filter fun p => p.1 ∈ X) =
      X.sigma fun a => range (nn a) by
        ext ⟨a, i⟩; simp only [mem_filter, mem_sigma, mem_range]
        constructor
        · rintro ⟨⟨-, hi⟩, ha⟩; exact ⟨ha, hi⟩
        · rintro ⟨ha, hi⟩; exact ⟨⟨hXY ha, hi⟩, ha⟩]
    simp [card_sigma]
  -- Hall's condition
  let t : {p // p ∈ L} → Finset (Σ _ : W, ℕ) := fun p => R.filter fun q => r p.1.1 q.1
  have hHallC : ∀ s : Finset {p // p ∈ L}, #s ≤ #(s.biUnion t) := by
    intro s
    set A' := s.image fun p => p.1.1 with hA'
    have hA'A : A' ⊆ A := by
      intro a ha
      obtain ⟨p, -, rfl⟩ := mem_image.1 ha
      exact (mem_sigma.1 p.2).1
    have h1 : #s ≤ ∑ a ∈ A', n a := by
      rw [← hfib A' A n hA'A]
      refine card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) (fun p _ p' _ h => Subtype.ext h)
      exact mem_filter.2 ⟨p.2, mem_image.2 ⟨p, hp, rfl⟩⟩
    set NB := B.filter fun b => ∃ a ∈ A', r a b with hNB
    have h2 : ∑ b ∈ NB, n b ≤ #(s.biUnion t) := by
      rw [← hfib NB B n (filter_subset _ _)]
      refine card_le_card fun q hq => ?_
      obtain ⟨hqR, hqN⟩ := mem_filter.1 hq
      obtain ⟨-, a, ha, hra⟩ := mem_filter.1 hqN
      obtain ⟨p, hp, rfl⟩ := mem_image.1 ha
      exact mem_biUnion.2 ⟨p, hp, mem_filter.2 ⟨hqR, hra⟩⟩
    refine h1.trans (le_trans ?_ h2)
    rcases A'.eq_empty_or_nonempty with he | ⟨a₀, ha₀⟩
    · rw [he, sum_empty]; exact Nat.zero_le _
    by_cases hbig : N - D < #A'
    · -- every vertex of `B` has a neighbour in `A'`
      have hNBB : NB = B := by
        refine filter_true_of_mem fun b hb => ?_
        by_contra hno
        push Not at hno
        have hsub : A' ⊆ A.filter fun a => ¬ r a b := fun a ha =>
          mem_filter.2 ⟨hA'A ha, hno a ha⟩
        have h3 := card_le_card hsub
        have h4 := card_filter_add_card_filter_not (s := A) (p := fun a => r a b)
        have := hdB b hb
        omega
      rw [hNBB, ← hsum]
      exact sum_le_sum_of_subset hA'A
    · push Not at hbig
      calc ∑ a ∈ A', n a ≤ ∑ _a ∈ A', hi :=
            sum_le_sum fun a ha => hhi a (mem_union_left _ (hA'A ha))
        _ = #A' * hi := by rw [sum_const, smul_eq_mul]
        _ ≤ (N - D) * hi := Nat.mul_le_mul_right _ hbig
        _ ≤ D * lo := hHall
        _ ≤ #(B.filter fun b => r a₀ b) * lo := Nat.mul_le_mul_right _ (hdA a₀ (hA'A ha₀))
        _ = ∑ _b ∈ B.filter (fun b => r a₀ b), lo := by rw [sum_const, smul_eq_mul]
        _ ≤ ∑ b ∈ B.filter (fun b => r a₀ b), n b :=
            sum_le_sum fun b hb => hlo b (mem_union_right _ (mem_filter.1 hb).1)
        _ ≤ ∑ b ∈ NB, n b := sum_le_sum_of_subset fun b hb =>
            mem_filter.2 ⟨(mem_filter.1 hb).1, a₀, ha₀, (mem_filter.1 hb).2⟩
  obtain ⟨f, hfinj, hft⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hHallC
  -- the copies of `B` used, and the multigraph
  set g : (Σ _ : W, ℕ) → (Σ _ : W, ℕ) := fun p => if h : p ∈ L then f ⟨p, h⟩ else p with hg
  have hgR : ∀ p ∈ L, g p ∈ R ∧ r p.1 (g p).1 := fun p hp => by
    simp only [hg, dif_pos hp]
    exact mem_filter.1 (hft ⟨p, hp⟩)
  have hginj : Set.InjOn g L := fun p hp p' hp' h => by
    simp only [hg, dif_pos (mem_coe.1 hp), dif_pos (mem_coe.1 hp')] at h
    exact congrArg Subtype.val (hfinj h)
  have himg : L.image g = R := eq_of_subset_of_card_le
    (fun q hq => by obtain ⟨p, hp, rfl⟩ := mem_image.1 hq; exact (hgR p hp).1)
    (by rw [card_image_of_injOn hginj, hcardL, hcardR, hsum])
  refine ⟨fun a b => #(L.filter fun p => p.1 = a ∧ (g p).1 = b), ⟨fun a b hab => ?_,
    fun a ha => ?_, fun b hb => ?_⟩⟩
  · obtain ⟨p, hp⟩ := card_pos.1 hab
    obtain ⟨hpL, rfl, rfl⟩ := mem_filter.1 hp
    exact ⟨(mem_sigma.1 hpL).1, (mem_sigma.1 (hgR p hpL).1).1, (hgR p hpL).2⟩
  · have ha' : #(L.filter fun p => p.1 ∈ ({a} : Finset W)) = n a := by
      rw [hL, hfib {a} A n (singleton_subset_iff.2 ha), sum_singleton]
    rw [← ha', card_eq_sum_card_fiberwise (s := L.filter fun p => p.1 ∈ ({a} : Finset W))
      (f := fun p => (g p).1) (t := B) fun p hp =>
        (mem_sigma.1 (hgR p (mem_filter.1 hp).1).1).1]
    refine sum_congr rfl fun b _ => congrArg card ?_
    ext p; simp [and_assoc]
  · have hb' : #(R.filter fun p => p.1 ∈ ({b} : Finset W)) = n b := by
      rw [hR, hfib {b} B n (singleton_subset_iff.2 hb), sum_singleton]
    have : #(L.filter fun p => (g p).1 = b) = n b := by
      rw [← hb', ← himg, filter_image,
        card_image_of_injOn (hginj.mono (by intro p hp; exact (mem_filter.1 hp).1))]
      congr 1; ext p; simp
    rw [← this, card_eq_sum_card_fiberwise (s := L.filter fun p => (g p).1 = b)
      (f := fun p => p.1) (t := A) fun p hp => (mem_sigma.1 (mem_filter.1 hp).1).1]
    refine sum_congr rfl fun a _ => congrArg card ?_
    ext p; simp only [mem_filter]; tauto

/-- **Proposition 8.10**: a spanning subgraph with the prescribed degrees. -/
theorem exists_degree_subgraph {N D lo hi : ℕ} (hA : #A = N) (hB : #B = N)
    (hdA : ∀ a ∈ A, D ≤ #(B.filter fun b => r a b))
    (hdB : ∀ b ∈ B, D ≤ #(A.filter fun a => r a b))
    (hlo : ∀ v ∈ A ∪ B, lo ≤ n v) (hhi : ∀ v ∈ A ∪ B, n v ≤ hi)
    (hsum : ∑ a ∈ A, n a = ∑ b ∈ B, n b)
    (hroom : (N - D) * hi + 2 * hi ^ 2 + 2 * hi < D * lo) :
    ∃ E : Finset (W × W), E ⊆ A ×ˢ B ∧ (∀ p ∈ E, r p.1 p.2) ∧
      (∀ a ∈ A, #(E.filter fun p => p.1 = a) = n a) ∧
      (∀ b ∈ B, #(E.filter fun p => p.2 = b) = n b) := by
  classical
  obtain ⟨m, hm⟩ := exists_bmult hA hB hdA hdB hlo hhi hsum (by omega)
  obtain ⟨m', hm', hle⟩ := exists_simple_of_bmult hA hB hdA hdB hlo hhi hroom m hm
  have hm01 : ∀ a b, m' a b = if 0 < m' a b then 1 else 0 := by
    intro a b
    have := hle a b
    split_ifs <;> omega
  refine ⟨(A ×ˢ B).filter fun p => 0 < m' p.1 p.2, filter_subset _ _, fun p hp => ?_,
    fun a ha => ?_, fun b hb => ?_⟩
  · exact (hm'.supp _ _ (mem_filter.1 hp).2).2.2
  · rw [← hm'.row a ha, sum_congr rfl fun b _ => hm01 a b, ← sum_filter, sum_const,
      smul_eq_mul, Nat.mul_one]
    refine card_bij (fun p _ => p.2) (fun p hp => ?_) (fun p hp p' hp' h => ?_) (fun b hb => ?_)
    · obtain ⟨h1, hpa⟩ := mem_filter.1 hp
      obtain ⟨h2, hpos⟩ := mem_filter.1 h1
      refine mem_filter.2 ⟨(mem_product.1 h2).2, ?_⟩
      rw [← hpa]; exact hpos
    · exact Prod.ext ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm) h
    · obtain ⟨hb, hpos⟩ := mem_filter.1 hb
      exact ⟨(a, b), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, hpos⟩, rfl⟩, rfl⟩
  · rw [← hm'.col b hb, sum_congr rfl fun a _ => hm01 a b, ← sum_filter, sum_const,
      smul_eq_mul, Nat.mul_one]
    refine card_bij (fun p _ => p.1) (fun p hp => ?_) (fun p hp p' hp' h => ?_) (fun a ha => ?_)
    · obtain ⟨h1, hpb⟩ := mem_filter.1 hp
      obtain ⟨h2, hpos⟩ := mem_filter.1 h1
      refine mem_filter.2 ⟨(mem_product.1 h2).1, ?_⟩
      rw [← hpb]; exact hpos
    · exact Prod.ext h ((mem_filter.1 hp).2.trans (mem_filter.1 hp').2.symm)
    · obtain ⟨ha, hpos⟩ := mem_filter.1 ha
      exact ⟨(a, b), mem_filter.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, hpos⟩, rfl⟩, rfl⟩

end BKLOT
