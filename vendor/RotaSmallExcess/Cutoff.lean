module
public import RotaSmallExcess.Main
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.FieldSimp

/-! Section 4. Sum the values of the affine lower bound at integer left
endpoints. No analytic integration or rounding assumptions are needed. -/

@[expose] public section
namespace RotaSmallExcess
open Finset

variable {n q : ℕ} {δ B : ℝ}

private theorem endpointReal {k x y : ℝ} (hk : 0 ≤ k) (hδ : 0 < δ)
    (hl : y+k ≤ B) (hu : B ≤ y+k+1)
    (bound : B ≤ δ*(x+y-B)) (hy : 0 ≤ y) :
    2*δ*x*B - (1+δ)*(B-y)^2 ≤ 2*δ*x*(y+k+1) - (1+δ)*(k*(k+1)) := by
  have ht : (1+δ)*k ≤ δ*x := by
    nlinarith only [bound,hy,mul_le_mul_of_nonneg_left hl (show 0 ≤ 1+δ by linarith)]
  have h₁ := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr hu)
  have h₂ := mul_nonneg (show 0 ≤ 1+δ by linarith) (add_nonneg hk (sq_nonneg (B-y-k)))
  linarith only [h₁,h₂]

/-- General cutoff in scaled units. B is the upper endpoint of the
number of labels to place, allowing a nonintegral endpoint. -/
theorem realCutoff (hn : 0 < n) (d : ℕ → ℕ) (mono : Antitone d)
    (total : ∑ i ∈ range (n+q), d i = q*n)
    (hδ : 0 < δ) (hδ' : δ < 1/5) (lo : (q : ℝ) ≤ B) (hi : B ≤ δ*(n+q-B))
    (area : 2*(q:ℝ)*n + (1+δ)*(B-q)^2 ≤ 2*δ*n*B) :
    ∃ k : ℕ, q ≤ k ∧ (k:ℝ) ≤ B ∧
      (k:ℝ) ≤ δ*((n:ℝ) - (k-q:ℕ)) ∧
      (d k:ℝ) + (k-q:ℕ) ≤ δ*((n:ℝ) - (k-q:ℕ)) := by
  let K := ⌊B⌋₊ - q
  have hfloor : q ≤ ⌊B⌋₊ := Nat.le_floor lo
  have hl : (q:ℝ) + K ≤ B := by
    rw [←Nat.cast_add,show q + K = ⌊B⌋₊ by unfold K; omega]
    exact Nat.floor_le ((Nat.cast_nonneg q).trans lo)
  have hu : B < (q:ℝ)+K+1 := by
    rw [←Nat.cast_add,show q + K = ⌊B⌋₊ by unfold K; omega]
    exact Nat.lt_floor_add_one _
  have hnn : (0:ℝ) < n := by exact_mod_cast hn
  have hnq : B < (n:ℝ) + q := by
    have e := mul_le_mul_of_nonneg_left (show (n:ℝ)+q-B ≤ n by linarith) hδ.le
    nlinarith [mul_lt_mul_of_pos_right hδ' hnn,Nat.cast_nonneg (α := ℝ) q]
  have hkn : q+K+1 ≤ n+q := by
    have h : (q:ℝ) + K < n + (q:ℝ) := hl.trans_lt hnq
    exact Nat.succ_le_of_lt (by exact_mod_cast h)
  by_contra! bad
  have line (t : ℕ) (ht : t ≤ K) :
      δ*n < (d (q+t):ℝ) + (1+δ)*t := by
    have hl' : (↑(q+t) : ℝ) ≤ B := by
      push_cast; linarith [show (t:ℝ) ≤ K by exact_mod_cast ht]
    have hb : (↑(q+t):ℝ) ≤ δ*((n:ℝ) - (q+t-q:ℕ)) := by
      rw [Nat.add_sub_cancel_left]
      apply (hl'.trans hi).trans
      apply mul_le_mul_of_nonneg_left _ hδ.le
      push_cast at hl'; linarith
    have b := bad (q+t) (by omega) hl' hb
    rw [Nat.add_sub_cancel_left] at b
    linarith
  have start : (q:ℝ)*(δ*n) ≤ ∑ i ∈ range q, (d i:ℝ) := by
    calc
      _ = ∑ _i ∈ range q, δ*(n:ℝ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi'
        have u : (d q:ℝ) ≤ d i := by exact_mod_cast mono (mem_range.mp hi').le
        have b := line 0 (by omega)
        simp at b
        linarith
  have next := sum_lt_sum_of_nonempty (s := range (K+1)) ⟨0,mem_range.mpr (Nat.succ_pos K)⟩
    (fun i hi' => line i (Nat.le_of_lt_succ (mem_range.mp hi')))
  rw [sum_const,card_range,nsmul_eq_mul,sum_add_distrib, ← mul_sum] at next
  have pref : (∑ i ∈ range (q+(K+1)), (d i:ℝ)) ≤ (q:ℝ)*n := by
    have h : (∑ i ∈ range (q+(K+1)), d i) ≤ q*n := by
      rw [←total]
      exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)
    exact_mod_cast h
  rw [sum_range_add] at pref
  have ser : (∑ i ∈ range (K+1), (i:ℝ))*2 = ((K:ℝ)+1)*K := by
    have u := sum_range_id_mul_two (K+1)
    rw [Nat.add_sub_cancel] at u
    have hu' := congrArg (Nat.cast (R := ℝ)) u
    push_cast at hu'
    exact hu'
  have last := endpointReal (Nat.cast_nonneg K) hδ hl hu.le hi (Nat.cast_nonneg q)
  push_cast at next
  linarith only [area,start,next,pref,last,congrArg (fun z => (1+δ)*z) ser]
/-- The conclusions needed to use placement alone and the frequency test. -/
def WorksAt (n q : ℕ) (d : ℕ → ℕ) (δ : ℝ) : Prop :=
  ∃ k : ℕ, q ≤ k ∧ 16*k ≤ n ∧
    (k:ℝ) ≤ δ*((n-(k-q):ℕ):ℝ) ∧
    ((d k+(k-q):ℕ):ℝ) ≤ δ*((n-(k-q):ℕ):ℝ)

private theorem placementCutoff (hn : 0 < n) (d : ℕ → ℕ) (mono : Antitone d)
    (total : ∑ i ∈ range (n+q), d i = q*n)
    (hδ : 0 < δ) (hδ' : δ < 1/5) (lo : (q : ℝ) ≤ B) (hi : B ≤ δ*(n+q-B))
    (area : 2*(q:ℝ)*n + (1+δ)*(B-q)^2 ≤ 2*δ*n*B)
    (small : 16*B ≤ n) : WorksAt n q d δ := by
  obtain ⟨k,hk,hb,h₁,h₂⟩ := realCutoff hn d mono total hδ hδ' lo hi area
  have hk' : 16*k ≤ n := by exact_mod_cast (show 16*(k:ℝ) ≤ n by linarith)
  refine ⟨k,hk,hk',?_,?_⟩
  · rw [Nat.cast_sub (by omega)]; exact h₁
  · rw [Nat.cast_add,Nat.cast_sub (show k-q ≤ n by omega)]; exact h₂

/-- Corollary 4.2. With 1% excess, stop at the placement bound n/16. -/
theorem onePercentCutoff (hn : 0 < n) (d : ℕ → ℕ) (mono : Antitone d)
    (total : ∑ i ∈ range (n+q), d i = q*n) (hq : 100*q ≤ n) :
    WorksAt n q d (19/100) := by
  have h : 100*(q:ℝ) ≤ n := by exact_mod_cast hq
  have y := Nat.cast_nonneg (α := ℝ) q
  have x := Nat.cast_nonneg (α := ℝ) n
  apply placementCutoff (B := (n:ℝ)/16) hn d mono total (by norm_num) (by norm_num)
  · linarith
  · linarith
  · nlinarith only [mul_le_mul_of_nonneg_right h x,mul_le_mul_of_nonneg_right h y,
      sq_nonneg (n:ℝ)]
  · linarith

/-- Corollary 4.3. The older bound can use the higher graph density
1−3999/100000. Use the maximal endpoint, which depends on q. -/
theorem earlierCutoff (hn : 0 < n) (d : ℕ → ℕ) (mono : Antitone d)
    (total : ∑ i ∈ range (n+q), d i = q*n) (hq : 1250*q ≤ n) :
    WorksAt n q d (3999/100000) := by
  have h : 1250*(q:ℝ) ≤ n := by exact_mod_cast hq
  have y := Nat.cast_nonneg (α := ℝ) q
  have x := Nat.cast_nonneg (α := ℝ) n
  apply placementCutoff (B := 3999*((n:ℝ)+q)/103999) hn d mono total
    (by norm_num) (by norm_num)
  · linarith
  · linarith
  · nlinarith only [mul_le_mul_of_nonneg_right h x,mul_le_mul_of_nonneg_right h y,
      sq_nonneg (n:ℝ)]
  · linarith

end RotaSmallExcess
