module

public import RotaHighGirth.GrowingDecoder
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

@[expose] public section
namespace RotaHighGirth.Growing.Permission
open Finset RotaAllocation RotaRectangular
open scoped Classical
noncomputable section
variable {E I J : Type*} [DecidableEq E] [Fintype E] {n m : ℕ}
variable {Q : Fin n → Finset E} {A : Finset E}

def mean [Fintype I] (f : I → ℝ) : ℝ := (∑ i, f i) / Fintype.card I

theorem mean_mono [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    mean f ≤ mean g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

theorem mean_const [Fintype I] [Nonempty I] (x : ℝ) :
    mean (fun _ : I => x) = x := by
  have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := I)).ne'
  simp only [mean,sum_const,card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ x h

theorem mean_sum [Fintype I] (s : Finset J) (f : I → J → ℝ) :
    mean (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, mean (fun i => f i j) := by
  unfold mean
  rw [sum_comm,div_eq_mul_inv,sum_mul]
  simp only [div_eq_mul_inv]

theorem mean_pi [Fintype I] [Fintype J] [DecidableEq I] (f : I → J → ℝ) :
    mean (fun p : I → J => ∏ i, f i (p i)) = ∏ i, mean (f i) := by
  unfold mean
  rw [← Fintype.prod_sum f,prod_div_distrib,prod_const,card_univ,Fintype.card_fun,
    Nat.cast_pow]

theorem mean_eval [Fintype I] [Fintype J] [Nonempty J] [DecidableEq I] (i : I) (f : J → ℝ) :
    mean (fun p : I → J => f (p i)) = mean f := by
  let g (t : I) (x : J) := if t = i then f x else 1
  have prod (p : I → J) : (∏ t, g t (p t)) = f (p i) := by simp [g]
  simp_rw [← prod]
  rw [mean_pi g,prod_eq_single i]
  · simp [g]
  · intro j _ ne
    simp [g,ne,mean_const]
  · simp

theorem mean_if [Fintype I] [DecidableEq I] (D : Finset I) (x y : ℝ) :
    mean (fun i => if i ∈ D then x else y) =
    (D.card*x + ((Fintype.card I : ℝ)-D.card)*y) / Fintype.card I := by
  have both := card_filter_add_card_filter_not (s := univ) (fun i => i ∈ D)
  rw [filter_mem_eq_inter,univ_inter,card_univ] at both
  have eq : (↑((univ.filter fun i => i ∉ D).card) : ℝ) = Fintype.card I - (D.card : ℝ) := by
    apply eq_sub_of_add_eq
    exact_mod_cast (Nat.add_comm ..).trans both
  unfold mean
  rw [sum_ite,filter_mem_eq_inter,univ_inter,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,eq]

end
end RotaHighGirth.Growing.Permission
