module

public import RotaHighGirth.GrowingTags
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
namespace RotaHighGirth.Growing.Permission
open Finset RotaAllocation RotaRectangular
open scoped Classical
noncomputable section
variable {E I J : Type*} [DecidableEq E] [Fintype E] {n m : ℕ}
variable {Q : Fin n → Finset E} {A : Finset E}

variable (r : E → Fin n) (b : E → Fin m)

omit [DecidableEq E] [Fintype E] in
theorem loadBound (hm : 0 < m) (small : ∀ i, 400*(tags r b A i).card ≤ m) :
    mean (fun s => Real.exp ((hits r b A s).card - (n:ℝ)/100)) ≤
      Real.exp (-(n:ℝ)/200) := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  let f (i : Fin n) (x : Fin m) := if x ∈ tags r b A i then Real.exp 1 else 1
  have score (s : Fin n → Fin m) : Real.exp ((hits r b A s).card : ℝ) =
      ∏ i, f i (s i) := by
    unfold hits
    rw [← sum_boole,Real.exp_sum]
    apply prod_congr rfl
    intro i _
    unfold f
    split <;> simp
  have step (i : Fin n) : mean (f i) ≤ Real.exp (1/200) := by
    unfold f
    rw [mean_if (tags r b A i) (Real.exp 1) 1,Fintype.card_fin]
    apply le_trans _ (Real.add_one_le_exp _)
    apply (div_le_iff₀ pos).mpr
    have bd : 400*((tags r b A i).card:ℝ) ≤ m := by exact_mod_cast small i
    nlinarith [mul_le_mul_of_nonneg_left Real.exp_one_lt_three.le
      (Nat.cast_nonneg (α := ℝ) (tags r b A i).card)]
  have cmp : mean (fun s : Fin n → Fin m => Real.exp ((hits r b A s).card:ℝ)) ≤
      Real.exp ((n:ℝ)/200) := by
    simp_rw [score]
    rw [mean_pi f, show (n:ℝ)/200 = n*(1/200:ℝ) by ring, Real.exp_nat_mul]
    refine (prod_le_prod₀ (f := fun i => mean (f i)) ?_ (fun i _ => step i)).trans_eq ?_
    · intro i _
      apply div_nonneg _ (by positivity)
      apply sum_nonneg
      intro x _
      unfold f
      split <;> positivity
    · simp
  have eq : mean (fun s => Real.exp ((hits r b A s).card - (n:ℝ)/100)) =
      mean (fun s => Real.exp ((hits r b A s).card:ℝ)) / Real.exp ((n:ℝ)/100) := by
    simp only [mean,Real.exp_sub,div_eq_mul_inv,← sum_mul]
    ring
  rw [eq]
  apply (div_le_div_of_nonneg_right cmp (Real.exp_pos _).le).trans_eq
  rw [← Real.exp_sub]
  congr 1
  ring

def miss (A : Finset E) (X : Fin n → Finset E) (p : Fin n → Fin n → Fin m) : ℝ :=
  ∏ j, if Disjoint (X j) (permit r b A (p j)) then (1:ℝ) else 0

theorem missBound (hm : 0 < m) (inj : Set.InjOn (fun e => (r e,b e)) A)
    (scale : 12*Real.log n/n ≤ 1/(m:ℝ)) (X : Fin n → Finset E) :
    mean (miss r b A X) ≤ Real.exp (-(12*Real.log n/n)*(↑(∑ j, (X j).card) : ℝ)) := by
  let f (j : Fin n) (s : Fin n → Fin m) : ℝ := if Disjoint (X j) (permit r b A s) then 1 else 0
  change mean (fun p : Fin n → Fin n → Fin m => ∏ j, f j (p j)) ≤ _
  rw [mean_pi f,Nat.cast_sum,mul_sum,Real.exp_sum]
  apply prod_le_prod₀
  · intro j _
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro s _
    unfold f
    split <;> norm_num
  intro j _
  apply (no_hit r b hm inj (X j)).trans
  apply Real.exp_le_exp.mpr
  calc
    _ = -(1/(m:ℝ)) * (X j).card := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (neg_le_neg scale) (by positivity)

end
end RotaHighGirth.Growing.Permission
