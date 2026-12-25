module
public import RotaHighGirth.LossAdvance

/-! Choose four blocks of unused columns by deterministic averaging of the sum of exponential row costs. -/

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

variable {O D : Fin n → Fin n → E} {a : ℝ} {i : Fin n}

open Real

def exposure (B P : Fin n → Finset E) (Q : Finset (Fin n)) (i : Fin n) : ℝ :=
  2^(Q \ columns B P i).card

theorem nextExposure (h : Frozen M B P k a)
    (Q T : Finset (Fin n)) (many : n ≤ 5*T.card) (pos : 0 < n) :
    ∃ j ∈ T, ∑ i, exposure B P (insert j Q) i ≤ (11/10:ℝ)*∑ i, exposure B P Q i := by
  have avg (i) :
      ∑ j ∈ T, exposure B P (insert j Q) i ≤ (T.card:ℝ)*(11/10)*exposure B P Q i := by
    have one (j) (_ : j ∈ T) : exposure B P (insert j Q) i ≤ exposure B P Q i +
        (if j ∉ columns B P i then exposure B P Q i else 0) := by
      unfold exposure
      split
      next out =>
        rw [← two_mul, mul_comm,← pow_succ]
        apply pow_le_pow_right₀ (by norm_num)
        have sub : insert j Q \ columns B P i ⊆ insert j (Q \ columns B P i) := by
          intro x hx
          obtain ⟨mem,bad⟩ := mem_sdiff.mp hx
          rcases mem_insert.mp mem with rfl | u
          · exact mem_insert_self ..
          exact mem_insert_of_mem (mem_sdiff.mpr ⟨u,bad⟩)
        exact (card_le_card sub).trans (card_insert_le ..)
      next inn =>
        have same : insert j Q \ columns B P i = Q \ columns B P i := by
          ext x
          by_cases e : x = j <;> simp [e,not_not.mp inn]
        simp [same]
    have le := sum_le_sum one
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at le
    have small : 10*(T.filter (fun j => j ∉ columns B P i)).card ≤ T.card := by
      have bad := card_le_card (show T.filter (fun j => j ∉ columns B P i) ⊆
          (columns B P i)ᶜ from fun _ h => mem_compl.mpr (mem_filter.mp h).2)
      rw [card_compl,Fintype.card_fin,h.rowCount] at bad
      have := h.big i
      omega
    apply le.trans
    rw [← add_mul]
    apply mul_le_mul_of_nonneg_right _ (by unfold exposure; positivity)
    have cast : 10*((T.filter (fun j => j ∉ columns B P i)).card:ℝ) ≤ T.card := by exact_mod_cast small
    linarith
  have all := sum_le_sum (s:=univ) (fun i _ => avg i)
  rw [sum_comm,← mul_sum,mul_assoc] at all
  by_contra! bad
  have high := sum_lt_sum_of_nonempty (card_pos.mp (by omega : 0 < T.card)) bad
  rw [sum_const,nsmul_eq_mul] at high
  exact high.not_ge all

theorem reservoir (h : Frozen M B P k a) (q : Scale n k b L)
    (bounds : Bounds n k a b) (S : Finset (Fin n)) (many : 22*n ≤ 100*S.card) :
    ∃ Q ⊆ S, Q.card = 4*b ∧ ∀ i, 3*b ≤ (Q ∩ columns B P i).card := by
  have nn := bounds.large
  have pick (d : ℕ) (le : d ≤ 4*b) :
      ∃ Q ⊆ S, Q.card = d ∧ ∑ i, exposure B P Q i ≤ (11/10:ℝ)^d*n := by
    induction d with
    | zero => exact ⟨∅,empty_subset _,rfl,by simp [exposure]⟩
    | succ d ih =>
      obtain ⟨Q,sub,sz,cost⟩ := ih (by omega)
      have dist := card_sdiff_add_card_eq_card sub
      have := q.small
      obtain ⟨j,hj,low⟩ := nextExposure h Q (S \ Q) (by omega) (by omega)
      obtain ⟨js,out⟩ := mem_sdiff.mp hj
      refine ⟨insert j Q,insert_subset js sub,by rw [card_insert_of_notMem out,sz],?_⟩
      apply low.trans
      rw [pow_succ',mul_assoc]
      exact mul_le_mul_of_nonneg_left cost (by norm_num)
  obtain ⟨Q,sub,sz,cost⟩ := pick (4*b) le_rfl
  have log : Real.log n ≤ (b:ℝ)/1000 := by
    have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    apply le_of_mul_le_mul_left _ np
    linarith [bounds.supply,mul_le_mul_of_nonneg_right bounds.small (Nat.cast_nonneg (α:=ℝ) b)]
  have bound : (11/10:ℝ)^(4*b)*n < (2:ℝ)^b := by
    have up : (n:ℝ) ≤ (5/4:ℝ)^b := by
      rw [← Real.exp_log (by exact_mod_cast (show 0 < n by omega) : (0:ℝ)<n)]
      apply le_trans (b:=Real.exp (b*(1/1000:ℝ))) (Real.exp_le_exp.mpr (by linarith))
      rw [Real.exp_nat_mul]
      apply pow_le_pow_left₀ (Real.exp_pos _).le
      have low := Real.add_one_le_exp (-(1/1000))
      rw [Real.exp_neg] at low
      have le := (le_inv_comm₀ (by norm_num : (0:ℝ) < -(1/1000)+1) (Real.exp_pos _)).mp low
      exact le.trans (by norm_num)
    rw [pow_mul]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left up (by positivity))
    rw [← mul_pow]
    exact pow_lt_pow_left₀ (by norm_num) (by norm_num) (by have := q.cost; have := q.pos; omega)
  refine ⟨Q,sub,sz,?_⟩
  intro i
  have one := single_le_sum (f:=exposure B P Q) (fun _ _ => by unfold exposure; positivity) (mem_univ i)
  have strict := (one.trans cost).trans_lt bound
  have lt : (Q \ columns B P i).card < b :=
    lt_of_not_ge (fun e => strict.not_ge (pow_le_pow_right₀ (by norm_num) e))
  have := card_sdiff_add_card_inter Q (columns B P i)
  omega

end RotaHighGirth.Growing.Loss
