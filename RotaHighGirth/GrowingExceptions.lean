module
public import RotaHighGirth.GrowingTheorem

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v w : Fin n}
variable {L : Fin n → Finset (Fin n)} {S : Finset (Fin n)} {x y : E}

/-- An exceptional set of at most one percent of the rank does not obstruct
the required lower bound on occurrences outside small sets. -/
theorem exceptionalSpread (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (H : Finset E) (small : 100*H.card ≤ n)
    (cap : ∀ e ∉ H, 20 * freq B e ≤ 9*n) (T : Finset E) (size : T.card ≤ n) :
    n*n ≤ 2*(∑ i, (B i \ T).card) := by
  have row (i : Fin n) : (B i \ T).card + (T.filter fun e => e ∈ B i).card = n := by
    rw [filter_mem_eq_inter, inter_comm, card_sdiff_add_card_inter, baseSize rk (rows i)]
  have total := sum_congr (s₁ := univ) rfl (fun i _ => row i)
  rw [sum_add_distrib, countEdges univ T (fun i e => e ∈ B i),
    sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at total
  have hd (e : E) : 20 * freq B e ≤ 9*n + if e ∈ H then 20*n else 0 := by
    by_cases he : e ∈ H
    · rw [ite_eq_left he]
      have : freq B e ≤ n := by
        simpa [freq] using card_le_univ (univ.filter fun i => e ∈ B i)
      omega
    · rw [ite_eq_right he,add_zero]
      exact cap e he
  have bound := sum_le_sum (s := T) (fun e _ => hd e)
  rw [← mul_sum, sum_add_distrib, sum_const, ← sum_filter, sum_const,
    Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at bound
  have low : (T.filter fun e => e ∈ H).card ≤ H.card :=
    card_le_card (fun _ h => (mem_filter.mp h).2)
  have le : 2*(∑ e ∈ T, freq B e) ≤ n*n := by
    nlinarith only [bound, Nat.mul_le_mul_right n size, Nat.mul_le_mul_right n low,
      Nat.mul_le_mul_right n small]
  unfold freq at le
  omega

/-- Keep exactly the requested column labels after the auxiliary placement.
The rows realizing those requests may have changed. -/
theorem reduceLocks {A : Fin n → Fin n → E} {J : Fin n → Finset (Fin n)}
    (lock : ∀ j, (L j).card ≤ k) (inj : ∀ j, Set.InjOn (O j) ↑(J j))
    (sub : ∀ j, (L j).image (A j) ⊆ (J j).image (O j)) (keep : Keeps J O G) :
    ∃ K : Fin n → Finset (Fin n), (∀ j, (K j).card ≤ k) ∧
      ∀ j, (K j).image (G j) = (L j).image (A j) := by
  let K (j : Fin n) := (J j).filter fun i => O j i ∈ (L j).image (A j)
  have eq (j : Fin n) : (K j).image (O j) = (L j).image (A j) := by
    ext e
    constructor
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp h
      exact (mem_filter.mp hi).2
    · intro h
      obtain ⟨i,hi,rfl⟩ := mem_image.mp (sub j h)
      exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,h⟩,rfl⟩
  refine ⟨K,?_,?_⟩
  · intro j
    have p : Set.InjOn (O j) ↑(K j) := (inj j).mono (coe_subset.mpr (filter_subset _ _))
    rw [← card_image_iff.mpr p,eq]
    exact card_image_le.trans (lock j)
  · intro j
    rw [← eq]
    exact image_congr (fun i hi => keep j (mem_filter.mp hi).1)

end RotaHighGirth.Growing
