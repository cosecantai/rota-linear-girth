module
public import RotaHighGirth.GrowingCrossing

/-! Part F §3.3. A large vacancy shortfall makes almost every witness
small enough for its label set to be closed already. This forces all
unreached labels to be heavy and contradicts the vacancy count. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset RotaAllocation RotaRectangular
open scoped Classical
variable {E : Type*} [DecidableEq E] {ρ : Finset E → ℕ}
  {m n t K s b : ℕ} {H : Finset E} {U B : Fin m → Finset E}
  {T F W : Fin n → Finset E}

omit [DecidableEq E] in
theorem fewLargeWitnesses (dim : m+t=n) (kp : 0 < K)
    (fail : ∑ j, ρ (F j) < ∑ i, (U i).card + n*t)
    (compare : 2*(∑ i, ((U i).card - s)) ≤ ∑ j, (ρ (F j) - s))
    (low : ∀ j, s ≤ ρ (F j)) (short : s + 2*K ≤ n) :
    (univ.filter fun j => n ≤ ρ (F j) + K).card < 4*t := by
  let L := univ.filter fun j => n ≤ ρ (F j) + K
  have q : (∑ j, (ρ (F j) - s)) + n*s = ∑ j, ρ (F j) := by
    rw [show n*s = ∑ _ : Fin n, s by simp,← sum_add_distrib]
    exact sum_congr rfl fun j _ => Nat.sub_add_cancel (low j)
  have h := sum_le_sum (s:=univ) (fun i _ => show (U i).card ≤ (U i).card - s + s by omega)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  have g := sum_le_sum (s:=L) (fun j hj => show n-s ≤ 2*(ρ (F j)-s) by
    have := (mem_filter.mp hj).2
    omega)
  rw [sum_const,smul_eq_mul,← mul_sum] at g
  have d := sum_le_sum_of_subset (f:=fun j => ρ (F j) - s) (subset_univ L)
  have eq : n*s = m*s + t*s := by rw [← add_mul,dim]
  have eq' : t*(n-s) + t*s = n*t := by rw [← mul_add,Nat.sub_add_cancel (by omega),mul_comm]
  apply lt_of_mul_lt_mul_right _ (by omega : 0 ≤ n-s)
  change L.card * (n-s) < _
  linarith

theorem smallClosed (law : RankLaw ρ)
    (girth : ∀ X, X.card + K ≤ n → ρ X = X.card)
    {X : Finset E} (small : ρ X + K < n) : ρ X = X.card := by
  have bound := law.bound X
  by_contra ne
  obtain ⟨Y,hy,sz⟩ := exists_subset_card_eq (show ρ X + 1 ≤ X.card by omega)
  have := law.mono hy
  rw [girth Y (by omega)] at this
  omega


theorem noLargeShortfall (law : RankLaw ρ) (dim : m+t=n) (kp : 0 < K) (tk : t ≤ K)
    (girth : ∀ X, X.card + K ≤ n → ρ X = X.card)
    (fail : ∑ j, ρ (F j) < ∑ i, (U i).card + n*t)
    (compare : ∀ s, (∀ j, s ≤ ρ (F j)) → (∃ j, s = ρ (F j)) →
      2*(∑ i, ((U i).card - s)) ≤ ∑ j, (ρ (F j) - s))
    (span : ∀ j, W j ⊆ F j ∧ (W j).card = ρ (F j))
    (fixed : ∀ j, T j ⊆ F j ∧ (T j).card = t)
    (rare : ∀ x ∉ H, (univ.filter fun j => x ∈ W j).card + b + 4*t ≤ n)
    (often : ∀ x ∈ univ.biUnion U, (univ.filter fun j => x ∉ F j).card ≤ b)
    (heavy : ∀ x ∈ univ.biUnion U, x ∈ H → ∀ j, x ∈ F j)
    (multiplicity : ∀ x, (univ.filter fun i => x ∈ U i).card +
      (univ.filter fun j => x ∈ T j).card ≤ n) :
    ∀ j, n < ρ (F j) + 2*K := by
  intro j
  by_contra! bad
  obtain ⟨a,_,ha⟩ := exists_min_image univ (fun l => ρ (F l)) ⟨j,mem_univ j⟩
  have low := fun l => ha l (mem_univ l)
  have le := low j
  have few := fewLargeWitnesses dim kp fail (compare _ low ⟨a,rfl⟩) low (by omega)
  let Y := univ.biUnion U
  have all (l : Fin n) : Y ⊆ F l := by
    intro x hx
    apply heavy x hx _ l
    by_contra out
    have cost := rare x out
    have q := often x hx
    have cov : (univ : Finset (Fin n)) ⊆ (univ.filter fun j => x ∈ W j) ∪
        (univ.filter fun j => x ∉ F j) ∪ (univ.filter fun j => n ≤ ρ (F j) + K) := by
      intro c hc
      by_cases h : n ≤ ρ (F c) + K
      · exact mem_union_right _ (mem_filter.mpr ⟨hc,h⟩)
      apply mem_union_left
      by_cases mem : x ∈ F c
      · have eq : W c = F c := eq_of_subset_of_card_le (span c).1
          ((smallClosed law girth (not_le.mp h)).symm.trans (span c).2.symm).le
        exact mem_union_left _ (mem_filter.mpr ⟨hc,eq.symm ▸ mem⟩)
      exact mem_union_right _ (mem_filter.mpr ⟨hc,mem⟩)
    have h := (card_le_card cov).trans (card_union_le ..)
    rw [card_univ,Fintype.card_fin] at h
    have := card_union_le (univ.filter fun j => x ∈ W j) (univ.filter fun j => x ∉ F j)
    omega
  have sz : Y.card ≤ ρ (F a) := (card_le_card (all a)).trans_eq
    (smallClosed law girth (by omega)).symm
  have col (l : Fin n) (_ : l ∈ univ) : Y.card + t ≤ ρ (F l) + (T l ∩ Y).card := by
    have sub := law.mono (union_subset (fixed l).1 (all l))
    have := card_union_le (T l) Y
    have := (fixed l).2
    rw [girth _ (by omega)] at sub
    have := card_union_add_card_inter (T l) Y
    omega
  have total := sum_le_sum col
  rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,smul_eq_mul] at total
  have count := sum_le_sum (s:=Y) (fun x _ => multiplicity x)
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm Y.card] at count
  simp_rw [card_filter] at count
  rw [sum_comm,sum_comm (f:=fun x j => if x ∈ T j then 1 else 0)] at count
  have ux (i) : (∑ x ∈ Y, if x ∈ U i then 1 else 0) = (U i).card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (show U i ⊆ Y from
      subset_biUnion_of_mem _ (mem_univ i))]
  have tx (j) : (∑ x ∈ Y, if x ∈ T j then 1 else 0) = (T j ∩ Y).card := by
    rw [← card_filter,filter_mem_eq_inter,inter_comm]
  simp_rw [ux,tx] at count
  omega

end RotaHighGirth.Growing
