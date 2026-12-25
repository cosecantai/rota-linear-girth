module
public import RotaSmallExcess.Theorem

/-! The frequency hypothesis in Section 5 implies the parallel-class bound. -/

@[expose] public section
namespace RotaSmallExcess
open scoped Classical
open Finset

private theorem freqImpliesCount {Z : Type*} [Fintype Z] {n : ℕ} (B : Fin n → Z → Prop)
    (hn : 0 < n) (rows : ∀ i, num (B i) ≤ n)
    (rare : 10000*num (fun z => 100*num (fun i => B i z) < 99*n) ≤ n) :
    50 * Fintype.card Z ≤ 51*n := by
  let R (z : Z) := 100*num (fun i => B i z) < 99*n
  have total : ∑ z, num (fun i => B i z) ≤ n*n := by
    rw [←num_exchange B]
    simpa using (sum_le_sum (s := univ) (fun i _ => rows i))
  have each (z : Z) : bit (¬ R z) * (99*n) ≤ 100*num (fun i => B i z) := by
    by_cases hz : R z
    · simp [hz]
    · simp only [hz,not_false_eq_true,bit_true,one_mul]
      exact Nat.le_of_not_lt hz
  have h := sum_le_sum (s := univ) (fun z _ => each z)
  rw [←sum_mul,←num_sum,←mul_sum] at h
  have cross : 99*num (fun z => ¬R z) ≤ 100*n := by
    apply Nat.le_of_mul_le_mul_right _ hn
    nlinarith only [h,Nat.mul_le_mul_left 100 total]
  have := num_not R
  change 10000*num R ≤ n at rare
  omega

def rareLabels {E : Type*} {n : ℕ} (M : Matroid E) (B : Fin n → Set E) : Set (Set E) :=
  {z ∈ (fun x => M.closure {x}) '' (⋃ i, B i) |
    100*{i | z ∈ (fun x => M.closure {x}) '' B i}.ncard < 99*n}

private theorem num_ncard {Z : Type*} [Fintype Z] (p : Z → Prop) :
    num p = ({z | p z} : Set Z).ncard := by
  rw [←num_subtype,←Nat.card_eq_fintype_card,←Nat.card_coe_set_eq]; rfl

/-- At most n/10000 classes below 99% frequency implies the 2% excess bound. -/
theorem rareImpliesTwoPercent {E : Type*} {n : ℕ} (M : Matroid E) (B : Fin n → Set E)
    (hn : 0 < n) (rank : M.eRank = n) (base : ∀ i, M.IsBase (B i))
    (rare : 10000*(rareLabels M B).ncard ≤ n) :
    50 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 51*n := by
  let label (x : E) := M.closure {x}
  let L := label '' (⋃ i, B i)
  have size (i : Fin n) : (B i).encard = n := (base i).encard_eq_eRank.trans rank
  have fin (i : Fin n) := Set.finite_of_encard_eq_coe (size i)
  have hL : L.Finite := (Set.finite_iUnion fin).image label
  let _ := hL.fintype
  let P (i : Fin n) (z : L) := z.val ∈ label '' B i
  have rows (i : Fin n) : num (P i) ≤ n := by
    rw [num_ncard]
    have sub : Subtype.val '' {z | P i z} ⊆ label '' B i := by
      rintro _ ⟨z,hz,rfl⟩; exact hz
    rw [←Subtype.val_injective.injOn.ncard_image]
    have bound : (B i).ncard = n := by rw [Set.ncard_def,size]; simp
    exact (Set.ncard_le_ncard sub ((fin i).image _)).trans
      ((Set.ncard_image_le (fin i)).trans_eq bound)
  have card : Fintype.card L = L.ncard := by
    rw [← Nat.card_eq_fintype_card,Nat.card_coe_set_eq]
  change 50*L.ncard ≤ 51*n
  rw [←card]
  apply freqImpliesCount P hn rows
  rw [num_ncard,←Subtype.val_injective.injOn.ncard_image]
  apply le_trans _ rare
  apply Nat.mul_le_mul_left
  have fr : (rareLabels M B).Finite := hL.subset (fun _ h => h.1)
  refine Set.ncard_le_ncard ?_ fr
  rintro _ ⟨z,hz,rfl⟩
  refine ⟨z.property,?_⟩
  change 100 * num (fun i => P i z) < 99*n at hz
  rw [num_ncard] at hz
  exact hz

end RotaSmallExcess
