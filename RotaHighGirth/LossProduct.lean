module
public import RotaHighGirth.LossSample

/-! Product estimate for one dyadic interval of the clearance test.
Apply a common exponential tangent to each draw factor. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

open Real
variable {x w : ℝ} {K : Set E} {D : Finset E} {Ds : List (Finset E)}

def volume (Ds : List (Finset E)) := (Ds.map (fun D => (D.card : ℝ))).prod

def omission (Ds : List (Finset E)) (K : Set E) :=
  (Ds.map fun D => ((misses D K).card : ℝ)/D.card).sum

omit [DecidableEq E] in
theorem normEq (w : ℝ) (K : Set E) (D : Finset E) :
    norm w K D = (D.card : ℝ) - (1-w) * (misses D K).card := by
  have h : norm w K D = ∑ e ∈ D, ((1:ℝ) - (if e ∉ K then 1-w else 0)) := by
    apply sum_congr rfl
    intro e _
    by_cases g : e ∈ K <;> simp [g]
  rw [h,sum_sub_distrib,← sum_filter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul]
  unfold misses
  ring

omit [DecidableEq E] in
theorem tangent (hw : 0 < w) (K : Set E)
    (Ds : List (Finset E)) (pools : ∀ D ∈ Ds, D.Nonempty)
    (a : ℝ) (ha : 0 < 1-(1-w)*a) :
    denom w K Ds ≤ volume Ds * (1-(1-w)*a)^Ds.length *
      exp (((Ds.length:ℝ)*a - omission Ds K) * ((1-w)/(1-(1-w)*a))) := by
  let z := 1-(1-w)*a
  let h := (1-w)/z
  induction Ds with
  | nil => simp [denom,volume,omission]
  | cons D Ds ih =>
    let y := a - ((misses D K).card : ℝ)/D.card
    have pos : 0 < (D.card : ℝ) := by exact_mod_cast card_pos.mpr (pools D (by simp))
    have hz : 0 < z := ha
    have one : norm w K D ≤ D.card * z * exp (y*h) := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp (y*h))
        (mul_nonneg pos.le ha.le))
      rw [normEq]
      apply le_of_eq
      unfold y h
      field_simp
      unfold z
      ring
    have st := ih (fun A g => pools A (List.mem_cons_of_mem _ g))
    have tail := (denomPos hw K Ds (fun A g => pools A (List.mem_cons_of_mem _ g))).le
    apply (mul_le_mul one st tail (by positivity)).trans
    apply le_of_eq
    have e : (((D::Ds).length:ℝ)*a - omission (D::Ds) K) * ((1-w)/(1-(1-w)*a)) =
        y*h + ((Ds.length:ℝ)*a - omission Ds K)*h := by
      unfold omission h y z
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      ring
    rw [e,exp_add]
    change _ = ((D.card:ℝ) * volume Ds) * z^(Ds.length+1) * _
    rw [pow_succ]
    unfold h z
    ring

omit [DecidableEq E] in
theorem volumeNonneg (Ds : List (Finset E)) : 0 ≤ volume Ds := by
  induction Ds with
  | nil => exact zero_le_one
  | cons D Ds ih => exact mul_nonneg (Nat.cast_nonneg _) ih

omit [DecidableEq E] in
theorem productBound (hx : 0 ≤ x)
    (pools : ∀ D ∈ Ds, D.Nonempty) (length : 99*(n:ℝ) ≤ 100*Ds.length)
    (many : (Ds.length:ℝ)*(1-exp (-x)) ≤ omission Ds K) :
    denom (exp (-(3+x))) K Ds ≤ volume Ds * exp (-(9/10)*(n:ℝ)*x) := by
  let w := exp (-(3+x))
  let a := 1-exp (-x)
  have aw : 0 < w := exp_pos _
  have bw : w ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have ha : 0 ≤ a := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have le : a ≤ x := by unfold a; linarith [add_one_le_exp (-x)]
  have eq : 1-(1-w)*a = exp (-x)*(1 + a*exp (-3)) := by
    unfold a w
    rw [show -(3+x) = -x + -3 by ring,exp_add]
    ring
  have hz : 0 < 1-(1-w)*a := by rw [eq]; positivity
  have small : exp (-3) ≤ 1/12 := by
    rw [exp_neg,inv_le_comm₀ (exp_pos _) (by norm_num)]
    have e : exp 3 = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
    rw [e]
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 5/2) (by linarith [exp_one_gt_d9] : 5/2 ≤ exp 1) 3]
  have upper : 1-(1-w)*a ≤ exp (-(11/12)*x) := by
    rw [eq,show -(11/12)*x = -x+x/12 by ring,exp_add]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    linarith [add_one_le_exp (x/12),mul_le_mul_of_nonneg_left small ha]
  apply (tangent aw K Ds pools a hz).trans
  have e : exp (((Ds.length:ℝ)*a - omission Ds K) * ((1-w)/(1-(1-w)*a))) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr many)
      (div_nonneg (sub_nonneg.mpr bw) hz.le))
  refine (mul_le_of_le_one_right (mul_nonneg (volumeNonneg _) (pow_nonneg hz.le _)) e).trans ?_
  apply mul_le_mul_of_nonneg_left _ (volumeNonneg _)
  apply (pow_le_pow_left₀ hz.le upper Ds.length).trans
  rw [← exp_nat_mul,exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_right length hx]

end RotaHighGirth.Growing.Loss
