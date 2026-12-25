module
public import RotaHighGirth.LossInitial

/-! A free row outside any proper flat containing the column. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

theorem Data.sumRows (d : Data M B k t) (A : Finset E) :
    ∑ i, (A ∩ B i).card ≤ A.card := by
  rw [← card_biUnion (t:=fun i => A ∩ B i) (fun i _ j _ ne =>
    (d.sep i j ne).mono inter_subset_right inter_subset_right)]
  exact card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_left)

theorem Board.count (p : Board M B k P) : (univ.biUnion P).card ≤ 3*k*n := by
  refine card_biUnion_le.trans ((sum_le_sum (fun i _ => p.cap i)).trans_eq ?_)
  simp [mul_comm]

theorem Board.pick (d : Data M B k t) (p : Board M B k P)
    (closed : M.closure H = H) (inside : (↑(P j) : Set E) ⊆ H)
    (proper : ¬ M.E ⊆ H) :
    ∃ x ∈ univ.biUnion B, x ∉ H ∧ x ∉ univ.biUnion P ∧
      ∀ i, x ∈ B i → (P j ∩ B i).card = 0 ∧ 100*(univ.biUnion P ∩ B i).card < n := by
  let U := univ.biUnion P
  let cost (i : Fin n) := n*(P j ∩ B i).card + 100*(U ∩ B i).card
  let bad := univ.filter fun i => n ≤ cost i
  have pay : bad.card*n ≤ 303*k*n := by
    calc
      _ = ∑ _i ∈ bad, n := by simp
      _ ≤ ∑ i ∈ bad, cost i := sum_le_sum fun i h => (mem_filter.mp h).2
      _ ≤ ∑ i, cost i := sum_le_sum_of_subset (subset_univ _)
      _ = n*(∑ i, (P j ∩ B i).card) + 100*(∑ i, (U ∩ B i).card) := by
        unfold cost
        rw [sum_add_distrib,mul_sum,mul_sum]
      _ ≤ n*(3*k) + 100*(3*k*n) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ ((d.sumRows _).trans (p.cap j)))
          (Nat.mul_le_mul_left _ ((d.sumRows _).trans p.count))
      _ = _ := by ring
  have blocked : (U ∪ bad.biUnion B).card ≤ 306*k*n := by
    have a := card_biUnion_le (s:=bad) (t:=B)
    simp [d.size] at a
    exact (card_union_le ..).trans ((Nat.add_le_add p.count (a.trans pay)).trans_eq (by ring))
  have avail : (U ∪ bad.biUnion B).card < (misses (univ.biUnion B) H).card := by
    by_contra! le
    have crit := (p.tight j H closed inside proper).trans_le (Nat.mul_le_mul_left _ (le.trans blocked))
    have h : 2448*k^2 ≤ n := le_trans (Nat.mul_le_mul_right _ (by decide : 2448 ≤ 10^6)) d.large
    have ub : 4*(k+1)*(306*k*n) ≤ n*n := by
      calc
        _ ≤ 4*(2*k)*(306*k*n) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 4 (by have := d.pos; omega))
        _ = 2448*k^2*n := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ h
    exact crit.not_ge ub
  obtain ⟨x,hx,hout⟩ := exists_mem_notMem_of_card_lt_card avail
  obtain ⟨g,no⟩ := mem_filter.mp hx
  refine ⟨x,g,no,fun h => hout (mem_union_left _ h),?_⟩
  intro i hi
  have lo : cost i < n := lt_of_not_ge fun le =>
    hout (mem_union_right _ (mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,le⟩,hi⟩))
  unfold cost U at lo
  refine ⟨?_,by omega⟩
  by_contra! nz
  have := Nat.mul_le_mul_left n (show 1 ≤ (P j ∩ B i).card by omega)
  omega

def add (P : Fin n → Finset E) (j : Fin n) (x : E) (i : Fin n) :=
  if i = j then insert x (P i) else P i

@[simp] theorem addSelf (P : Fin n → Finset E) (j : Fin n) (x : E) :
    add P j x j = insert x (P j) := by simp [add]

theorem Board.extend (d : Data M B k t) (p : Board M B k P)
    (closed : M.closure H = H) (inside : (↑(P j) : Set E) ⊆ H)
    (proper : ¬ M.E ⊆ H) (room : (P j).card < 3*k) :
    ∃ x ∈ M.E, x ∉ H ∧ Board M B k (add P j x) ∧
      (P j).card + 1 = (add P j x j).card ∧
      (univ.biUnion P).card < (univ.biUnion (add P j x)).card := by
  obtain ⟨x,sub,no,unused,ok⟩ := p.pick d closed inside proper
  have g := d.ground sub
  have fresh (i) : x ∉ P i := fun h => unused (mem_biUnion.mpr ⟨i,mem_univ _,h⟩)
  have size : (add P j x j).card = (P j).card + 1 := by rw [addSelf,card_insert_of_notMem (fresh j)]
  have covers : univ.biUnion (add P j x) = insert x (univ.biUnion P) := by
    ext e
    simp only [mem_biUnion,mem_univ,true_and,mem_insert]
    constructor
    · rintro ⟨i,hi⟩
      by_cases h : i = j
      · subst i
        rw [addSelf] at hi
        exact (mem_insert.mp hi).imp_right fun m => ⟨j,m⟩
      exact Or.inr ⟨i,by simpa [add,h] using hi⟩
    rintro (rfl|⟨i,h⟩)
    · exact ⟨j,by simp⟩
    exact ⟨i,by unfold add; split <;> simp [h]⟩
  refine ⟨x,g,no,⟨?_,?_,?_,?_,?_,?_,?_⟩,size.symm,by rw [covers,card_insert_of_notMem unused]; omega⟩
  · intro i
    unfold add
    split
    · exact insert_subset sub (p.sub i)
    exact p.sub i
  · intro i
    by_cases h : i = j
    · subst i
      rw [addSelf,coe_insert,(p.ind j).insert_indep_iff_of_notMem (fresh j)]
      exact ⟨g,fun he => no (closed ▸ M.closure_subset_closure inside he)⟩
    simpa [add,h] using p.ind i
  · intro i l ne
    by_cases a : i = j
    · subst i
      simp [add,ne.symm,fresh,p.sep _ _ ne]
    by_cases b : l = j
    · subst l
      simp [add,a,fresh,p.sep _ _ ne]
    simpa [add,a,b] using p.sep i l ne
  · intro l i
    by_cases a : l = j
    · subst l
      rw [addSelf]
      by_cases hi : x ∈ B i
      · rw [insert_inter_of_mem hi,card_eq_zero.mp (ok i hi).1]; simp
      rw [insert_inter_of_notMem hi]
      exact p.single j i
    simpa [add,a] using p.single l i
  · intro i
    by_cases h : i = j
    · subst i; omega
    simpa [add,h] using p.cap i
  · intro i
    rw [covers]
    by_cases hi : x ∈ B i
    · rw [insert_inter_of_mem hi,card_insert_of_notMem (fun m => unused (mem_inter.mp m).1)]
      have := (ok i hi).2
      omega
    rw [insert_inter_of_notMem hi]
    exact p.light i
  intro i K cl inc pr
  apply p.tight i K cl _ pr
  exact (coe_subset.mpr (show P i ⊆ add P j x i by unfold add; split <;> simp)).trans inc

end RotaHighGirth.Growing.Loss
