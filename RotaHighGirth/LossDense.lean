module
public import RotaHighGirth.GrowingDense
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-! A deterministic substitute for sampling k+1 flats without replacement. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {U : Finset E} {H : ℕ → Set E} {t : ℝ}

def misses (U : Finset E) (H : Set E) := U.filter fun x => x ∉ H

def deg (H : ℕ → Set E) (D : Finset ℕ) (x : E) := (D.filter fun i => x ∉ H i).card

omit [DecidableEq E] in
theorem double (U : Finset E) (H : ℕ → Set E) (D : Finset ℕ) :
    ∑ x ∈ U, (deg H D x : ℝ) = ∑ i ∈ D, ((misses U (H i)).card : ℝ) := by
  unfold deg misses
  exact_mod_cast countEdges U D (fun x i => x ∉ H i)

theorem sparse (hk : 1 ≤ k) (ht : 0 < t)
    (dense : ∀ i < 2*k, ((misses U (H i)).card : ℝ) ≤ t * U.card) :
    ∃ A ⊆ U, (U.card : ℝ) ≤ 2*A.card ∧ ∀ x ∈ A, (deg H (range (2*k)) x : ℝ) ≤ 4*k*t := by
  let D := range (2*k)
  let A := U.filter fun x => (deg H D x : ℝ) ≤ 4*k*t
  refine ⟨A,filter_subset _ _,?_,fun x h => (mem_filter.mp h).2⟩
  have cost : ((U \ A).card : ℝ)*(4*k*t) ≤ (2*k:ℝ)*(t*U.card) := by
    calc
      _ = ∑ _x ∈ U \ A, 4*(k:ℝ)*t := by rw [sum_const,nsmul_eq_mul]
      _ ≤ ∑ x ∈ U \ A, (deg H D x : ℝ) := by
        apply sum_le_sum
        intro x hx
        obtain ⟨h,g⟩ := mem_sdiff.mp hx
        exact le_of_not_ge fun le => g (mem_filter.mpr ⟨h,le⟩)
      _ ≤ ∑ x ∈ U, (deg H D x : ℝ) :=
        sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => by positivity)
      _ = ∑ i ∈ D, ((misses U (H i)).card : ℝ) := double ..
      _ ≤ ∑ _i ∈ D, t*U.card := sum_le_sum fun i h => dense i (mem_range.mp h)
      _ = _ := by simp [D,nsmul_eq_mul]
  have eq : ((U \ A).card : ℝ) + A.card = U.card := by
    exact_mod_cast card_sdiff_add_card_eq_card (show A ⊆ U from filter_subset _ _)
  have hp : (0:ℝ) < 2*k*t := by positivity
  apply le_of_mul_le_mul_right _ hp
  linarith [congrArg (fun x : ℝ => x * (4*k*t)) eq]

theorem thin (hk : 1 ≤ k) (ht : 0 < t) (low : 0 ≤ 1-4*t)
    (dense : ∀ i < 2*k, ((misses U (H i)).card : ℝ) ≤ t * U.card)
    (j : ℕ) (hj : j ≤ k+1) :
    ∃ D ⊆ range (2*k), D.card = j ∧ ∃ W ⊆ U,
      (U.card : ℝ) * (1-4*t)^j ≤ 2*W.card ∧ ∀ x ∈ W, ∀ i ∈ D, x ∈ H i := by
  obtain ⟨A,aU,big,good⟩ := sparse hk ht dense
  suffices aux : ∀ l ≤ k+1, ∃ D ⊆ range (2*k), D.card = l ∧ ∃ W ⊆ A,
      (U.card : ℝ) * (1-4*t)^l ≤ 2*W.card ∧ ∀ x ∈ W, ∀ i ∈ D, x ∈ H i by
    obtain ⟨D,d,sz,W,w,g,h⟩ := aux j hj
    exact ⟨D,d,sz,W,w.trans aU,g,h⟩
  intro l
  induction l with
  | zero => exact fun _ => ⟨∅,empty_subset _,rfl,A,Subset.rfl,by simpa,by simp⟩
  | succ l ih =>
    intro hl
    obtain ⟨D,d,sz,W,w,g,h⟩ := ih (by omega)
    let T := range (2*k) \ D
    have size : k ≤ T.card := by rw [show T = range (2*k) \ D from rfl,card_sdiff_of_subset d,card_range,sz]; omega
    have cost : ∑ i ∈ T, ((misses W (H i)).card : ℝ) ≤ ∑ _i ∈ T, 4*t*W.card := by
      rw [← double]
      calc
        _ ≤ ∑ _x ∈ W, 4*(k:ℝ)*t := by
          apply sum_le_sum
          intro x hx
          refine le_trans ?_ (good x (w hx))
          exact_mod_cast card_le_card (filter_subset_filter _ (show T ⊆ range (2*k) from sdiff_subset))
        _ = (k:ℝ)*(4*t*W.card) := by rw [sum_const,nsmul_eq_mul]; ring
        _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; gcongr
    have pick : ∃ i ∈ T, ((misses W (H i)).card : ℝ) ≤ 4*t*W.card := by
      by_contra! bad
      exact cost.not_gt (sum_lt_sum_of_nonempty (card_pos.mp (hk.trans size)) bad)
    obtain ⟨i,hi,light⟩ := pick
    obtain ⟨inr,new⟩ := mem_sdiff.mp hi
    let V := W \ misses W (H i)
    have eq : (V.card : ℝ) + (misses W (H i)).card = W.card := by
      exact_mod_cast card_sdiff_add_card_eq_card (show misses W (H i) ⊆ W from filter_subset _ _)
    refine ⟨insert i D,insert_subset inr d,by rw [card_insert_of_notMem new,sz],
      V,sdiff_subset.trans w,?_,?_⟩
    · rw [pow_succ,← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right g low]
    intro x hx a ha
    obtain ⟨inW,safe⟩ := mem_sdiff.mp hx
    rcases mem_insert.mp ha with rfl|old
    · exact Classical.byContradiction fun out => safe (mem_filter.mpr ⟨inW,out⟩)
    exact h x inW a old

omit [DecidableEq E] in
theorem retention (hn : 4 ≤ n) (hk : 1 ≤ k) (ht : 0 < t) (tiny : 100*t ≤ 1)
    (slow : 100*t*k ≤ Real.log n) :
    2 ≤ (n:ℝ)*(1-4*t)^(k+1) := by
  have base : Real.exp (-(8*t)) ≤ 1-4*t := by
    rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have h : 0 ≤ 1-4*t := by linarith
    nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (8*t)) h]
  have h4 : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  let a : ℝ := (↑(k+1 : ℕ) : ℝ)*(8*t)
  have ea : Real.exp a * Real.exp a ≤ n := by
    rw [← Real.exp_add,← Real.le_log_iff_exp_le (by linarith : (0:ℝ) < n)]
    unfold a
    push_cast
    nlinarith
  have h2 : 2*Real.exp a ≤ n := by nlinarith [sq_nonneg (Real.exp a - 2)]
  have ne : (Real.exp a)⁻¹ ≤ (1-4*t)^(k+1) := by
    rw [← Real.exp_neg,show -a = (↑(k+1 : ℕ) : ℝ)*(-(8*t)) by unfold a; ring,
      Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Real.exp_pos _).le base _
  calc
    _ ≤ (n:ℝ)*(Real.exp a)⁻¹ := by rwa [← div_eq_mul_inv,le_div_iff₀ (Real.exp_pos _)]
    _ ≤ _ := mul_le_mul_of_nonneg_left ne (by positivity)

theorem triangular (rk : M.eRank = n) (z : ℕ → E)
    (closed : ∀ i < 2*k, M.closure (H i) = H i)
    (out : ∀ i < 2*k, z i ∈ M.E ∧ z i ∉ H i)
    (later : ∀ i j, i < j → j < 2*k → z i ∈ H j)
    (D : Finset ℕ) (sub : D ⊆ range (2*k))
    (W : Finset E) (inside : ∀ x ∈ W, ∀ i ∈ D, x ∈ H i) :
    M.eRk W + D.card ≤ n := by
  induction D using Finset.strongInductionOn generalizing W with
  | _ D ih =>
    by_cases he : D.Nonempty
    case neg =>
      rw [not_nonempty_iff_eq_empty.mp he,card_empty,Nat.cast_zero,add_zero,← rk]
      exact M.eRk_le_eRank _
    let i := D.min' he
    have mem : i ∈ D := min'_mem D he
    have lim := mem_range.mp (sub mem)
    have hi : z i ∈ M.E \ M.closure W := by
      refine ⟨(out i lim).1,fun h => (out i lim).2 ?_⟩
      rw [← closed i lim]
      exact M.closure_subset_closure (fun y hy => inside y hy i mem) h
    have le := ih (D.erase i) (erase_ssubset mem) ((erase_subset ..).trans sub)
      (insert (z i) W) (by
        intro y hy j hj
        obtain ⟨ne,inD⟩ := mem_erase.mp hj
        rcases mem_insert.mp hy with rfl | old
        · exact later i j ((min'_le D j inD).lt_of_ne ne.symm) (mem_range.mp (sub inD))
        exact inside y old j inD)
    rw [coe_insert,eRk_insert_eq_add_one hi,add_assoc,add_comm (1 : ℕ∞),
      ← Nat.cast_succ,Nat.succ_eq_add_one,card_erase_add_one mem] at le
    exact le

/-- The greedy reservation sequence cannot make 2k additions. -/
theorem noLongChain (rk : M.eRank = n)
    (loss : ∀ A ⊆ U, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A)
    (size : U.card = n*n) (hn : 4 ≤ n) (hk : 1 ≤ k) (ht : 0 < t)
    (tiny : 100*t ≤ 1) (slow : 100*t*k ≤ Real.log n)
    (dense : ∀ i < 2*k, ((misses U (H i)).card : ℝ) ≤ t * U.card)
    (z : ℕ → E) (closed : ∀ i < 2*k, M.closure (H i) = H i)
    (out : ∀ i < 2*k, z i ∈ M.E ∧ z i ∉ H i)
    (later : ∀ i j, i < j → j < 2*k → z i ∈ H j) : False := by
  obtain ⟨D,d,sz,W,w,g,h⟩ := thin hk ht (by linarith) dense (k+1) le_rfl
  have big : n ≤ W.card := by
    rw [size,Nat.cast_mul,mul_assoc] at g
    have le := (mul_le_mul_of_nonneg_left (retention hn hk ht tiny slow)
      (Nat.cast_nonneg n)).trans g
    exact_mod_cast (by linarith : (n:ℝ) ≤ W.card)
  obtain ⟨A,sA,c⟩ := exists_subset_card_eq big
  have le := triangular rk z closed out later D d A (fun x hx => h x (sA hx))
  have b := (add_le_add_left (loss A (sA.trans w) c) _).trans le
  rw [sz,← Nat.cast_add,ENat.natCast_le_natCast] at b
  omega

end RotaHighGirth.Growing.Loss
