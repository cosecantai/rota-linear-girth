module

public import RotaHighGirth.GrowingAveraging
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

/-!
# Counting permission patterns by a weighted sum

A certificate of cost d has weight n⁻ᵈ. The sum over all possible
certificates factors into seven elementary subset sums and the charge
for two distinguished indices. This avoids a separate count for every
possible total number of exclusions.
-/

@[expose] public section
namespace RotaHighGirth.Growing.Permission
open Finset RotaAllocation RotaRectangular Real

private theorem subsetSum {E : Type*} (S : Finset E) {x : ℝ} (hx : 0 ≤ x) :
    (∑ A ∈ S.powerset, x^A.card) ≤ exp (S.card*x) := by
  have eq := prod_one_add (f := fun _ => x) S
  simp only [prod_const] at eq
  rw [← eq,exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact add_one_le_exp x) _

private theorem productBound {A B : Type*} {s : Finset A} {t : Finset B}
    {f : A → ℕ} {g : B → ℕ} {x u v : ℝ} (hx : 0 ≤ x)
    (a : (∑ i ∈ s, x^(f i)) ≤ exp u) (b : (∑ j ∈ t, x^(g j)) ≤ exp v) :
    (∑ p ∈ s ×ˢ t, x^(f p.1 + g p.2)) ≤ exp (u+v) := by
  rw [sum_product,exp_add]
  simp_rw [pow_add,← mul_sum,← sum_mul]
  exact mul_le_mul a b (sum_nonneg fun _ _ => by positivity) (exp_pos _).le

variable {E : Type*} [DecidableEq E] [Fintype E] {n : ℕ}
variable {ρ : Finset E → ℕ} {Q : Fin n → Finset E}

omit [DecidableEq E] in
/-- A list of occurrences indexed by columns uses three indices per entry. -/
private theorem editSum (hn : 0 < n) (size : Fintype.card E = n*n) :
    (∑ L : Fin n → Finset E, (1/(n:ℝ))^(edits L)) ≤ exp 1 := by
  let x := (1/(n:ℝ))^3
  have eq := Fintype.prod_sum (κ := fun _ : Fin n => Finset E)
    (fun _ U => x^U.card)
  simp only [prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum] at eq
  simp only [edits,pow_mul]
  change (∑ L : Fin n → Finset E, x^(∑ i, (L i).card)) ≤ exp 1
  rw [← eq]
  have sub := subsetSum (univ : Finset E) (show 0 ≤ x by unfold x; positivity)
  rw [powerset_univ,card_univ,size] at sub
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => by unfold x; positivity) sub n).trans
  rw [← exp_nat_mul]
  apply le_of_eq
  congr 1
  unfold x
  push_cast
  field_simp

omit [DecidableEq E] in
private theorem frontSum (hn : 0 < n) (size : Fintype.card E = n*n) :
    (∑ f : Front n E, (1/(n:ℝ))^(frontCost f)) ≤ exp 2 := by
  have hx : 0 ≤ 1/(n:ℝ) := by positivity
  have pair := productBound hx (editSum hn size) (editSum hn size)
  have index : (∑ _x : Fin n × Fin n, (1/(n:ℝ))^2) ≤ exp 0 := by
    rw [sum_const,card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul,exp_zero]
    push_cast
    field_simp
    exact le_rfl
  have all := productBound hx (f := fun _ => 2) index pair
  rw [univ_product_univ,univ_product_univ,show (0:ℝ)+(1+1)=2 by norm_num] at all
  exact all

omit [DecidableEq E] in
/-- Γ, W and O \ W each use two indices per occurrence. -/
private theorem pairSum (hn : 0 < n) (size : Fintype.card E = n*n) :
    (∑ A : Finset E, (1/(n:ℝ))^(2*A.card)) ≤ exp 1 := by
  have sub := subsetSum (univ : Finset E) (show 0 ≤ (1/(n:ℝ))^2 by positivity)
  rw [powerset_univ,card_univ,size] at sub
  simp only [pow_mul]
  apply sub.trans
  apply le_of_eq
  congr 1
  push_cast
  field_simp

private theorem backSum (hn : 0 < n) (size : Fintype.card E = n*n)
    (row : ∀ i, (Q i).card = n) (f : Front n E) (ok : valid f) :
    (∑ r ∈ backs Q f, (1/(n:ℝ))^(backCost r)) ≤ exp 6 := by
  have hx : 0 ≤ 1/(n:ℝ) := by positivity
  have first : (∑ Z ∈ (Q f.1.1).powerset, (1/(n:ℝ))^Z.card) ≤ exp 1 := by
    apply (subsetSum _ hx).trans
    rw [row, mul_one_div, div_self (by positivity)]
  have next : (∑ Z ∈ (Q f.1.1 ∪ f.2.2 f.1.2).powerset, (1/(n:ℝ))^Z.card) ≤ exp 2 := by
    apply (subsetSum _ hx).trans
    apply exp_le_exp.mpr
    rw [mul_one_div,div_le_iff₀ (by positivity)]
    have bound := card_union_le (Q f.1.1) (f.2.2 f.1.2)
    rw [row] at bound
    unfold valid at ok
    exact_mod_cast (show (Q f.1.1 ∪ f.2.2 f.1.2).card ≤ 2*n by omega)
  have two := pairSum hn size
  have all := productBound hx (productBound hx first next)
    (productBound hx (f := fun A : Finset E => 2*A.card) two
      (productBound hx (f := fun A : Finset E => 2*A.card) (g := fun A : Finset E => 2*A.card) two two))
  rw [show (1:ℝ)+2+(1+(1+1))=6 by norm_num] at all
  exact all

/-- All possible code weights have bounded total, even before enforcing
the length condition on the decoder output. -/
theorem codeSum (hn : 0 < n) (size : Fintype.card E = n*n)
    (row : ∀ i, (Q i).card = n) :
    (∑ c ∈ codes Q, (1/(n:ℝ))^(cost c)) ≤ exp 8 := by
  classical
  let x := 1/(n:ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have per (f : Front n E) :
      (∑ r : Back E, if valid f ∧ r ∈ backs Q f then x^cost (f,r) else 0)
        ≤ x^frontCost f * exp 6 := by
    by_cases ok : valid f
    · simp only [ok,true_and,cost,pow_add]
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (backSum hn size row f ok) (pow_nonneg hx _)
    simp only [ok,false_and,ite_false,sum_const_zero]
    positivity
  unfold codes
  rw [sum_filter,Fintype.sum_prod_type]
  refine (sum_le_sum (fun f _ => per f)).trans ?_
  rw [← sum_mul, show (8:ℝ)=2+6 by norm_num, exp_add]
  exact mul_le_mul_of_nonneg_right (frontSum hn size) (exp_pos _).le

/-- The three unused units of the code budget give the factor n⁻³. -/
private theorem charge (hn : 2 ≤ n) {d C : ℕ} (small : n*(d+3) ≤ 12*C) :
    exp (-(12*log n/n)*(C:ℝ)) ≤ (1/(n:ℝ))^d / (n:ℝ)^3 := by
  have pos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have one : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have count : (n:ℝ)*((d+3:ℕ):ℝ) ≤ 12*C := by exact_mod_cast small
  have exponent : -(12*log n/n)*(C:ℝ) ≤ ((d+3:ℕ):ℝ)*(-log n) := by
    rw [neg_mul,div_mul_eq_mul_div,mul_neg,neg_le_neg_iff,le_div_iff₀ pos]
    linarith only [mul_le_mul_of_nonneg_right count (log_nonneg one)]
  apply (exp_le_exp.mpr exponent).trans
  rw [exp_nat_mul, exp_neg, exp_log pos, pow_add, one_div, inv_pow (n:ℝ) 3, div_eq_mul_inv]

/-- A fixed family of forbidden patterns suffices for every permission
assignment. Summing directly over its weights bounds the union of all
failure events without grouping them by their volume. -/
theorem patternBound (hn : 2 ≤ n) (law : RankLaw ρ) (part : Partition univ Q)
    (rows : ∀ i, ρ (Q i) = (Q i).card) (full : ∀ i, ρ (Q i) = n)
    (rank : ρ univ = n) :
    ∃ A : Finset (Fin n → Finset E),
      (∑ X ∈ A, Real.exp (-(12*Real.log n/n)*(↑(∑ j, (X j).card) : ℝ))) ≤
        Real.exp 8/(n:ℝ)^3 ∧
      ∀ P V, Violation ρ P V → (fun j => V \ cl ρ (V ∩ P j)) ∈ A := by
  classical
  have row (i : Fin n) : (Q i).card = n := (rows i).symm.trans (full i)
  have size : Fintype.card E = n*n := by
    have total := part.sum_card
    rw [sum_const_nat (fun i _ => row i),card_univ,card_univ,Fintype.card_fin] at total
    exact total.symm
  obtain ⟨β,maps⟩ := coordinatesExist law part rows (by rwa [rank])
  let out := pattern ρ β Q
  let short := (codes Q).filter fun c => n*(cost c+3) ≤ 12*volume (out c)
  refine ⟨short.image out,?_,?_⟩
  · apply (sum_image_le_of_nonneg (fun _ _ => (exp_pos _).le)).trans
    calc
      _ ≤ ∑ c ∈ short, (1/(n:ℝ))^(cost c) / (n:ℝ)^3 :=
        sum_le_sum fun c hc => charge hn (mem_filter.mp hc).2
      _ ≤ ∑ c ∈ codes Q, (1/(n:ℝ))^(cost c) / (n:ℝ)^3 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ _ := by
        simp only [div_eq_mul_inv]
        rw [← sum_mul]
        have total := codeSum (by omega) size row
        simp only [div_eq_mul_inv] at total
        exact mul_le_mul_of_nonneg_right total (by positivity)
  · intro P V h
    obtain ⟨c,mem,decode,small⟩ := h.short hn law part rows full rank maps
    exact mem_image.mpr ⟨c,mem_filter.mpr ⟨mem,small⟩,decode⟩

end RotaHighGirth.Growing.Permission
