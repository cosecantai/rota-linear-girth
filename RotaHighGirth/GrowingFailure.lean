module
public import RotaHighGirth.MarkedBases

/-! Concentrated case, Part F. Use the union of unreached rows directly
as the obstruction. Greedy extensions in this union charge each rank
shortfall to a small set of missing incidences. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset RotaAllocation RotaRectangular
open scoped Classical
variable {E : Type*} [DecidableEq E] [Fintype E] {ρ : Finset E → ℕ}
  {m n t b K : ℕ} {A J : Finset E} {U : Fin m → Finset E}
  {T F : Fin n → Finset E} {C : Finset (Fin n)}

theorem extendUnreached (law : RankLaw ρ) {X : Finset E} (sub : X ⊆ A)
    (ind : ρ X = X.card) :
    ∃ I ⊆ A, X ⊆ I ∧ ρ I = I.card ∧ I.card = ρ A := by
  let f : E → ℝ := fun x => if x ∈ X then 1 else 0
  obtain ⟨I,hI,hi,cutoff⟩ := greedyCuts law f A
  have z : cut f 0 = univ := by
    ext x
    simp only [mem_cut,mem_univ,iff_true,f]
    split <;> norm_num
  have o : cut f 1 = X := by
    ext x
    simp only [mem_cut,f]
    split <;> simp_all only [le_refl,not_le.mpr zero_lt_one]
  have eq := cutoff 0
  rw [z,inter_univ,inter_univ] at eq
  have eq' := cutoff 1
  rw [o,inter_eq_right.mpr sub,ind] at eq'
  exact ⟨I,hI,inter_eq_right.mp (eq_of_subset_of_card_le inter_subset_right eq'.le),hi,eq.symm⟩

theorem extensionCharge (law : RankLaw ρ) (sub : ∀ i, U i ⊆ A)
    (ind : ∀ i, ρ (U i) = (U i).card)
    (often : ∀ x ∈ A, (univ.filter fun j => x ∉ F j).card ≤ b)
    (common : ∀ j, n ≤ 2*(univ.filter fun i => U i ⊆ F j).card) (pos : 0 < n)
    (few : 4*b ≤ n) :
    2*(∑ j, (ρ A - ρ (A ∩ F j))) ≤ ∑ i, (ρ A - (U i).card) := by
  choose I ia ui ii eq using fun i => extendUnreached law (sub i) (ind i)
  let X := fun i => I i \ U i
  let cost := fun i j => (X i \ F j).card
  have bound (i : Fin m) : ∑ j, cost i j ≤ b*(ρ A - (U i).card) := by
    have rew (j : Fin n) : cost i j = ∑ x ∈ X i, if x ∉ F j then 1 else 0 := by
      unfold cost
      rw [← card_filter]
      congr 1
      ext x
      simp
    simp_rw [rew]
    rw [sum_comm]
    have q := sum_le_sum (s:=X i) (fun x hx => often x (ia i (mem_sdiff.mp hx).1))
    simp_rw [← card_filter]
    rw [sum_const,smul_eq_mul,show (X i).card = ρ A - (U i).card by
      unfold X; rw [card_sdiff_of_subset (ui i),eq],mul_comm] at q
    exact q
  have low (j : Fin n) : n*(ρ A - ρ (A ∩ F j)) ≤ 2*∑ i, cost i j := by
    let D := univ.filter fun i => U i ⊆ F j
    have each (i : Fin m) (h : i ∈ D) : ρ A - ρ (A ∩ F j) ≤ cost i j := by
      have h1 := law.mono (inter_subset_inter (ia i) (Subset.refl (F j)))
      rw [indepSubset law (ii i) inter_subset_left] at h1
      have h2 := card_sdiff_add_card_inter (I i) (F j)
      rw [eq] at h2
      have h3 : I i \ F j ⊆ X i \ F j := by
        intro x hx
        obtain ⟨a,bx⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨a,fun h' => bx ((mem_filter.mp h).2 h')⟩,bx⟩
      have := card_le_card h3
      unfold cost
      omega
    have q := (sum_le_sum each).trans (sum_le_sum_of_subset (subset_univ D))
    rw [sum_const,smul_eq_mul] at q
    exact (Nat.mul_le_mul_right _ (common j)).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 q)
  have a := sum_le_sum (s:=univ) (fun i _ => bound i)
  have c := sum_le_sum (s:=univ) (fun j _ => low j)
  rw [← mul_sum] at a
  rw [← mul_sum,← mul_sum,sum_comm (f:=fun j i => cost i j)] at c
  apply le_of_mul_le_mul_left _ pos
  linarith [Nat.mul_le_mul_right (∑ i, (ρ A - (U i).card)) few]


/-- The obstruction spends less than two units of error for each newly
lost direction per exceptional row. No minimum over unreserved columns
or second application of the flag comparison is needed. -/
theorem failureCharge (law : RankLaw ρ) (bounded : ∀ S, ρ S ≤ n)
    (dim : m+t=n) (pos : 0 < n) (few : 4*b ≤ n)
    (sub : ∀ i, U i ⊆ A) (ind : ∀ i, ρ (U i) = (U i).card)
    (often : ∀ x ∈ A, (univ.filter fun j => x ∉ F j).card ≤ b)
    (common : ∀ j, n ≤ 2*(univ.filter fun i => U i ⊆ F j).card)
    (fixed : ∀ j, T j ⊆ F j)
    (fail : ∑ j, ρ (F j) < ∑ i, (U i).card + n*t)
    (reserved : t*(n - ρ (A ∪ J)) ≤ ∑ j ∈ C, (ρ (A ∪ T j) - ρ A)) :
    (∑ i, (ρ A - (U i).card)) + 2*(∑ j ∈ Cᶜ, (ρ (A ∪ T j) - ρ A))
      < 2*t*(ρ (A ∪ J) - ρ A) := by
  have ch := extensionCharge law sub ind often common pos few
  have a := sum_le_sum (s:=univ) (f:=fun j => (ρ (A ∪ T j) - ρ A) + ρ A)
      (g:=fun j => ρ (F j) + (ρ A - ρ (A ∩ F j))) (by
    intro j _
    have := law.sub A (F j)
    have := law.mono (union_subset_union (Subset.refl A) (fixed j))
    have := law.mono (show A ⊆ A ∪ T j from subset_union_left)
    omega)
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,
    ← sum_add_sum_compl C] at a
  have d : (∑ i, (ρ A - (U i).card)) + (∑ i, (U i).card) = m * ρ A := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ : Fin m, ρ A := sum_congr rfl fun i _ => Nat.sub_add_cancel
        ((ind i).symm.trans_le (law.mono (sub i)))
      _ = _ := by simp
  have z : n * ρ A = m * ρ A + t * ρ A := by rw [← add_mul,dim]
  have y : t*(n - ρ (A ∪ J)) + t*(ρ (A ∪ J) - ρ A) + t*ρ A = n*t := by
    rw [← mul_add,← mul_add,mul_comm n]
    congr 1
    have := bounded (A ∪ J)
    have := law.mono (show A ⊆ A ∪ J from subset_union_left)
    omega
  rw [mul_assoc 2]
  omega

omit [Fintype E] in
/-- The initial shortfall bound also limits the corank of the union. -/
theorem failureCorank (law : RankLaw ρ) (dim : m+t=n) (few : 3*t ≤ n)
    (sub : ∀ i, U i ⊆ A) (ind : ∀ i, ρ (U i) = (U i).card)
    (fail : ∑ j, ρ (F j) < ∑ i, (U i).card + n*t)
    (short : ∀ j, n ≤ ρ (F j) + 2*K) :
    n < ρ A + 3*K := by
  have q := sum_le_sum (s:=univ) (fun j _ => short j)
  rw [sum_const,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    smul_eq_mul] at q
  have h := sum_le_sum (s:=univ) (fun i _ => (ind i).symm.trans_le (law.mono (sub i)))
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at h
  apply lt_of_mul_lt_mul_left _ (by omega : 0 ≤ m)
  have a : m*n + n*t = n*n := by rw [mul_comm n t,← add_mul,dim]
  linarith [Nat.mul_le_mul_right K (show 2*n ≤ 3*m by omega)]

end RotaHighGirth.Growing
