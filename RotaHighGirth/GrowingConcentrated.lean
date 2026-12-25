module

public import RotaHighGirth.GrowingPermissionGrid

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open RotaSmallExcess

/-- The number of infrequent labels in a reference set of n is bounded
by one hundred times the mean number of departures. -/
theorem missingCommon (sizes : ∀ i, (B i).card = n) (U : Finset E) (size : U.card = n) :
    n*(U \ U.filter (fun x => n-n/100 ≤ freq B x)).card ≤
      100*(∑ i, (B i \ U).card) := by
  let D := U \ U.filter (fun x => n-n/100 ≤ freq B x)
  have missing (x : E) (hx : x ∈ D) : n ≤ 100*(n - freq B x) := by
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    have : ¬n-n/100 ≤ freq B x := fun h => out (mem_filter.mpr ⟨mem,h⟩)
    omega
  have le := sum_le_sum missing
  rw [sum_const,Nat.nsmul_eq_mul,mul_comm,← mul_sum] at le
  apply le.trans
  apply Nat.mul_le_mul_left
  apply (sum_le_sum_of_subset (s := D) (t := U) (f := fun x => n-freq B x) sdiff_subset).trans
  have h (x : E) (_ : x ∈ U) : n - freq B x + freq B x = n := by
    apply Nat.sub_add_cancel
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  have a := sum_congr (s₁ := U) rfl h
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,size] at a
  have add (i : Fin n) (_ : i ∈ (univ : Finset (Fin n))) :
      (B i \ U).card + (U ∩ B i).card = n := by
    rw [inter_comm,card_sdiff_add_card_inter,sizes]
  have b := sum_congr (s₁ := univ) rfl add
  rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,card_univ,Fintype.card_fin,sumFrequency] at b
  omega

/-- Every row is close to a fixed n-element set. The total departure
count controls how much has to be removed from that set. -/
theorem concentrated {d m : ℕ} (ext : TriangleThreshold N) (high : 2*N ≤ n)
    (large : 1000000 ≤ n) (hm : 0 < m) (scale : 12*Real.log n/n ≤ 1/(m:ℝ))
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (U : Finset E) (size : U.card = n)
    (limit : ∀ i, (B i \ U).card ≤ d)
    (total : 400*(n*d + 100*(∑ i, (B i \ U).card)) ≤ n*m) : Full M B := by
  let H := U.filter (fun x => n-n/100 ≤ freq B x)
  have sz : H.card + (U \ H).card = n := by
    rw [add_comm,card_sdiff_add_card_eq_card (filter_subset _ _),size]
  have gap : n*(U \ H).card ≤ 100*(∑ i, (B i \ U).card) :=
    missingCommon (fun i => baseSize rk (rows i)) U size
  have pay : 400*(d + (U \ H).card) ≤ m := by
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < n)
    rw [← Nat.mul_assoc,mul_comm n 400,Nat.mul_assoc,mul_add]
    omega
  have bound (i : Fin n) : 400*(B i \ H).card ≤ m := by
    apply le_trans _ pay
    apply Nat.mul_le_mul_left
    have sub : B i \ H ⊆ (B i \ U) ∪ (U \ H) := by
      intro x hx
      obtain ⟨a,b⟩ := mem_sdiff.mp hx
      by_cases h : x ∈ U
      · exact mem_union_right _ (mem_sdiff.mpr ⟨h,b⟩)
      exact mem_union_left _ (mem_sdiff.mpr ⟨a,h⟩)
    exact ((card_le_card sub).trans (card_union_le ..)).trans (Nat.add_le_add_right (limit i) _)
  have short : m ≤ n := by
    have nn : (1000000:ℝ) ≤ n := by exact_mod_cast large
    have npos : 0 < (n:ℝ) := by linarith
    have one : 1 ≤ Real.log n :=
      (Real.le_log_iff_exp_le npos).mpr (by linarith [Real.exp_one_lt_three])
    have mul := (div_le_div_iff₀ npos (by positivity : 0 < (m:ℝ))).mp scale
    have ge : 0 ≤ (m:ℝ) := by positivity
    exact_mod_cast (show (m:ℝ) ≤ n by nlinarith)
  exact permissionGrid (H := H) ext high large hm scale rk rows (by omega) (by omega)
    (fun x hx => (mem_filter.mp hx).2) (fun i => by have := bound i; omega) bound

end RotaHighGirth.Growing
