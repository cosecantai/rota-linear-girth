module

public import RotaHighGirth.GrowingExceptionalData

/-! Produce the exceptional data from the number of departures from U. -/

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k b : ℕ}
variable {B : Fin n → Finset E} {H T W Y U : Finset E} {X : Finset (Fin n)} {i₀ : Fin n}

private theorem departureDeficit (sizes : ∀ i, (B i).card = n) (uN : U.card = n) :
    (∑ e ∈ U, (n - freq B e)) = ∑ i, (B i \ U).card := by
  have miss (e : E) : n - freq B e + freq B e = n :=
    Nat.sub_add_cancel ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have total := sum_congr (s₁ := U) rfl fun e _ => miss e
  rw [sum_add_distrib, ← sumFrequency, sum_const, Nat.nsmul_eq_mul, uN] at total
  have placed := sum_congr (s₁ := univ) rfl fun i _ => (card_sdiff_add_card_inter (B i) U).trans
    (sizes i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at placed
  simp only [inter_comm U] at total
  omega

private theorem countLargeOutside (pos : 1 ≤ b)
    (cost : (∑ i, (B i \ U).card) ≤ b*(b*(k+1)))
    {A : Finset E} (avoid : ∀ e ∈ A, e ∉ U) (often : ∀ e ∈ A, b ≤ freq B e) :
    A.card ≤ b*(k+1) := by
  have left := sum_le_sum (s := A) often
  rw [sum_const, Nat.nsmul_eq_mul, mul_comm, ← sumFrequency] at left
  have right : (∑ i, (A ∩ B i).card) ≤ ∑ i, (B i \ U).card :=
    sum_le_sum fun i _ => card_le_card fun e h => mem_sdiff.mpr
      ⟨(mem_inter.mp h).2,avoid e (mem_inter.mp h).1⟩
  exact Nat.le_of_mul_le_mul_left (left.trans (right.trans cost)) pos

private theorem countExceptional (sizes : ∀ i, (B i).card = n) (uN : U.card = n)
    (pos : 1 ≤ b) (large : 2*10^8*(b*(k+1)) ≤ n)
    (cost : (∑ i, (B i \ U).card) ≤ b*(b*(k+1)))
    (rare : ∀ e ∉ H, e ∉ T → freq B e ≤ n/100) :
    (insert i₀ (univ.filter fun i => n ≤ 1000*(B i \ (H ∪ T)).card)).card ≤ b := by
  let D := U \ (H ∪ T)
  let Z := univ.filter fun i => n ≤ 1000*(B i \ (H ∪ T)).card
  have bound (e : E) (he : e ∈ D) : freq B e ≤ n - freq B e := by
    have h := (mem_sdiff.mp he).2
    have := rare e (fun ha => h (mem_union_left _ ha)) (fun ha => h (mem_union_right _ ha))
    omega
  have reserve : (∑ i, (D ∩ B i).card) ≤ b*(b*(k+1)) := by
    rw [sumFrequency]
    apply (sum_le_sum bound).trans
    apply (sum_le_sum_of_subset (show D ⊆ U from sdiff_subset)).trans
    rwa [departureDeficit sizes uN]
  have each (i : Fin n) (_ : i ∈ Z) :
      (B i \ (H ∪ T)).card ≤ (B i \ U).card + (D ∩ B i).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro e he
    obtain ⟨hi,notin⟩ := mem_sdiff.mp he
    by_cases h : e ∈ U
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_sdiff.mpr ⟨h,notin⟩, hi⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have cap : (∑ i ∈ Z, (B i \ (H ∪ T)).card) ≤ b*(b*(k+1)) + b*(b*(k+1)) := by
    apply (sum_le_sum each).trans
    rw [sum_add_distrib]
    exact Nat.add_le_add ((sum_le_sum_of_subset (subset_univ _)).trans cost)
      ((sum_le_sum_of_subset (subset_univ _)).trans reserve)
  have high := sum_le_sum (s := Z) fun i hi =>
    (show n ≤ 1000*(B i \ (H ∪ T)).card from (mem_filter.mp hi).2)
  rw [sum_const, Nat.nsmul_eq_mul, ← mul_sum] at high
  have few : Z.card < b := by
    by_contra! hb
    have lo := Nat.mul_le_mul hb large
    rw [← mul_assoc, mul_comm b (2*10^8), mul_assoc] at lo
    have nz : 0 < b*(b*(k+1)) := Nat.mul_pos pos (Nat.mul_pos pos (Nat.succ_pos k))
    omega
  exact (card_insert_le i₀ Z).trans few

/-- Derive all input labels, the exceptional rows, and an initial basis
of the contraction from a departure bound and one far row. -/
theorem exceptionalData (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (uN : U.card = n) (i₀ : Fin n) (b : ℕ) (pos : 1 ≤ b)
    (power : 4*n*n ≤ 2^(100*b))
    (cost : (∑ i, (B i \ U).card) ≤ b*(b*(k+1)))
    (far : 2*10^8*(b*(k+1)) ≤ (B i₀ \ U).card) :
    ∃ H T W Y X, ExceptionalData M B H T W Y X i₀ k b := by
  have sizes (i : Fin n) := baseSize rk (rows i)
  have large := far.trans ((card_le_card sdiff_subset).trans_eq (sizes i₀))
  have ka : k ≤ b*(k+1) := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ pos)
  have ba : b ≤ b*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  let V := univ.biUnion B
  let H := V.filter fun e => n < freq B e + b
  let T := V.filter fun e => e ∉ H ∧ n/100 < freq B e
  let X := insert i₀ (univ.filter fun i => n ≤ 1000*(B i \ (H ∪ T)).card)
  have used (e : E) (he : 0 < freq B e) : e ∈ V := by
    obtain ⟨i,hi⟩ := card_pos.mp he
    exact mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩
  have often (e : E) (he : e ∈ H) : n < freq B e + b := (mem_filter.mp he).2
  have ground : (H : Set E) ⊆ M.E := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (mem_filter.mp he).1
    exact (rows i).subset_ground hi
  have gap (e : E) (he : e ∉ H) : freq B e + b ≤ n := by
    by_contra! bad
    exact he (mem_filter.mpr ⟨used e (by omega),bad⟩)
  have heavy (e : E) (he : e ∈ T) : n/100 < freq B e := (mem_filter.mp he).2.2
  have rare (e : E) (he : e ∉ H) (ht : e ∉ T) : freq B e ≤ n/100 := by
    by_contra! bad
    exact ht (mem_filter.mpr ⟨used e (by omega), he,bad⟩)
  have missing := (departureDeficit sizes uN).trans_le cost
  have lost : (U \ H).card ≤ b*(k+1) := by
    have left := sum_le_sum (s := U \ H) fun e he =>
      (show b ≤ n - freq B e by have := gap e (mem_sdiff.mp he).2; omega)
    rw [sum_const, Nat.nsmul_eq_mul, mul_comm] at left
    exact Nat.le_of_mul_le_mul_left (left.trans
      ((sum_le_sum_of_subset sdiff_subset).trans missing)) pos
  have extra : (H \ U).card ≤ b*(k+1) := by
    apply countLargeOutside pos cost (fun _ he => (mem_sdiff.mp he).2)
    intro e he
    have := often e (mem_sdiff.mp he).1
    omega
  have lower : n ≤ H.card + b*(k+1) := by
    have h := card_le_card_sdiff_add_card (s := U) (t := H)
    omega
  have upper : H.card ≤ n + b*(k+1) := by
    have h := card_le_card_sdiff_add_card (s := H) (t := U)
    omega
  have thin : T.card ≤ 2*(b*(k+1)) := by
    have h₁ : (T \ U).card ≤ b*(k+1) := by
      apply countLargeOutside pos cost (fun _ he => (mem_sdiff.mp he).2)
      intro e he
      have := heavy e (mem_sdiff.mp he).1
      omega
    have h₂ : (T ∩ U).card ≤ (U \ H).card := card_le_card fun e he =>
      mem_sdiff.mpr ⟨(mem_inter.mp he).2, (mem_filter.mp (mem_inter.mp he).1).2.1⟩
    have h₃ := card_sdiff_add_card_inter T U
    omega
  have total : (∑ e ∈ H, (n - freq B e)) ≤ 2*b*(b*(k+1)) := by
    have add : (∑ e ∈ H \ U, (n - freq B e)) ≤ b*(b*(k+1)) := by
      have h := sum_le_sum (s := H \ U) fun e he =>
        (show n - freq B e ≤ b by have := often e (mem_sdiff.mp he).1; omega)
      rw [sum_const, Nat.nsmul_eq_mul, mul_comm] at h
      exact h.trans (Nat.mul_le_mul_left _ extra)
    have core := (sum_le_sum_of_subset (inter_subset_right (s₁ := H) (s₂ := U))).trans missing
    rw [← sdiff_union_inter H U, sum_union (disjoint_sdiff_inter H U), mul_assoc, two_mul]
    exact Nat.add_le_add add core
  obtain ⟨Y,hy,ys⟩ := chooseProjection (rows i₀) H
  let F := (B i₀ \ U).filter fun e => b < freq B e
  let W := (B i₀ \ U) \ (F ∪ Y)
  have low (e : E) (he : e ∈ W) : freq B e ≤ b := by
    by_contra! bad
    exact (mem_sdiff.mp he).2 (mem_union_left _ (mem_filter.mpr ⟨(mem_sdiff.mp he).1,bad⟩))
  have many : 10^8*(b*(k+1)) ≤ W.card := by
    have f : F.card ≤ b*(k+1) := countLargeOutside pos cost
      (fun _ h => (mem_sdiff.mp (mem_filter.mp h).1).2) (fun _ h => (mem_filter.mp h).2.le)
    have yc := baseSize (projectionRank rk ground) hy
    have hy' := projectRankLower hg ground
    rw [← rankCast, ENat.natCast_le_natCast] at hy'
    have h := card_union_le F Y
    have bd : (B i₀ \ U).card ≤ W.card + (F ∪ Y).card := card_le_card_sdiff_add_card
    omega
  refine ⟨H,T,W,Y,X,pos,power,large,ground,lower,upper,often,?_,thin,?_,heavy,rare,
    mem_insert_self ..,countExceptional sizes uN pos large cost rare,?_,?_,
    hy,ys,sdiff_subset.trans sdiff_subset,?_,?_,?_,many,?_,total⟩
  · exact disjoint_right.mpr fun _ he => (mem_filter.mp he).2.1
  · exact fun e he => gap e (mem_filter.mp he).2.1
  · intro i hi
    have bad : ¬ n ≤ 1000*(B i \ (H ∪ T)).card :=
      fun h => hi (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h⟩))
    omega
  · intro i hi ne
    exact (mem_filter.mp ((mem_insert.mp hi).resolve_left ne)).2
  · exact disjoint_right.mpr fun _ h hy => (mem_sdiff.mp h).2 (mem_union_right _ hy)
  · exact disjoint_right.mpr fun e h he => by have := low e h; have := often e he; omega
  · exact disjoint_right.mpr fun e h he => by have := low e h; have := heavy e he; omega
  · exact fun e he => (low e he).trans (by omega)

end RotaHighGirth.Growing
