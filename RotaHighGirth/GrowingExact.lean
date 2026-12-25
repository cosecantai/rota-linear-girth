module
public import RotaHighGirth.GrowingCore
public import RotaSmallExcess.Full

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation RotaSmallExcess
open scoped Classical

/-- The tripartite threshold supplied by the full checked graph theorem. -/
theorem triangleInput : ∃ N : ℕ, TriangleThreshold N :=
  thresholdOfCor16 BKLOT.cor16_ablp

/-- Full grids when the high-frequency set survives all small deletions.
The low-frequency set may have arbitrarily many distinct labels subject
to the row sizes. There is a uniform starting rank, not computed here. -/
theorem frequentGrid :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ {E : Type*} [DecidableEq E]
    (M : Matroid E) (B : Fin n → Finset E) (H : Finset E) (k a d : ℕ),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard) →
    2*k ≤ n → (↑H : Set E) ⊆ M.E → H.card = n+a →
    100*a ≤ n → k+8*d ≤ 99*a → 800*d ≤ n →
    (∀ e ∈ H, n-n/100 ≤ (univ.filter fun i => e ∈ B i).card) →
    (∀ e ∉ H, (univ.filter fun i => e ∈ B i).card ≤ n/100) →
    (∀ i, (B i \ H).card ≤ d) →
    (∀ Y ⊆ H, Y.card ≤ 2*k → M.Spanning (↑(H \ Y) : Set E)) →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  refine ⟨2*N+1,?_⟩
  intro n large E inst M B H k a d rk rows hg width ground size tight room lim often rare few robust
  have total : 8*(∑ i, (B i \ H).card) ≤ n*(8*d) := by
    have b := sum_le_sum (s := univ) fun i _ => few i
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at b
    exact (Nat.mul_le_mul_left 8 b).trans_eq (by ring)
  have small (Y : Finset E) (sub : Y ⊆ H) (low : Y.card ≤ 2*k) :
      n*(n-rank M (H \ Y)) ≤ ∑ e ∈ Y, freq B e := by
    have full : rank M (H \ Y) = n := by
      apply Nat.cast_injective (R := ℕ∞)
      rw [rankCast,(robust Y sub low).eRk_eq,rk]
    simp [full]
  obtain ⟨G,pg,base⟩ := frequent ext (by omega) (by omega) rk rows hg width ground size
    tight room (by omega) often rare (fun i => (few i).trans (by omega)) total small
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

/-- Choose the high-frequency set at the 99% threshold, with ties
allowed on either side. All other frequencies are permitted. The girth
deficit and number of outside entries per row may both be linear. -/
theorem splitFrequencyGrid :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ {E : Type*} [DecidableEq E]
    (M : Matroid E) (B : Fin n → Finset E) (H : Finset E) (k a d : ℕ),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard) →
    1 ≤ k → 36*k ≤ n → (↑H : Set E) ⊆ M.E → H.card = n+a →
    100*a ≤ n → 3*k+5*d ≤ 99*a → 100*(k+5*d) ≤ n →
    (∀ e ∈ H, n-n/100 ≤ (univ.filter fun i => e ∈ B i).card) →
    (∀ e ∉ H, (univ.filter fun i => e ∈ B i).card ≤ n - n/100) →
    (∀ i, (B i \ H).card ≤ d) →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  refine ⟨2*N+1,?_⟩
  intro n large E inst M B H k a d rk rows hg hk width ground size tight room lim often rare few
  have total : 5*(∑ i, (B i \ H).card) ≤ n*(5*d) := by
    have b := sum_le_sum (s := univ) fun i _ => few i
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at b
    exact (Nat.mul_le_mul_left 5 b).trans_eq (by ring)
  obtain ⟨G,pg,base⟩ := splitFrequency ext (by omega) rk rows hg hk width ground size
    tight room lim often rare (fun i => (few i).trans (by omega)) total
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

/-- A full grid on the original entries with a dense family of used
parallel classes. The frequency threshold allows ties on either side.
The total outside count and the maximum row count are separate. -/
theorem denseGrid :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ {E : Type*} [DecidableEq E]
    (M : Matroid E) (B : Fin n → Finset E) (K : Finset (Set E)) (k a t : ℕ),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard) →
    1 ≤ k → 100*a ≤ n → 3*k+t ≤ 99*a → 100*(k+t) ≤ n →
    (∀ e ∈ K, n-n/100 ≤ (univ.filter fun i => e ∈ (B i).image fun x => M.closure {x}).card) →
    (∀ e ∉ K, (univ.filter fun i => e ∈ (B i).image fun x => M.closure {x}).card ≤ n-n/100) →
    K.card = n+a →
    (∀ i, ((B i).image (fun x => M.closure {x}) \ K).card ≤ n/100) →
    5*(∑ i, ((B i).image (fun x => M.closure {x}) \ K).card) ≤ n*t →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  refine ⟨2*N+1,?_⟩
  intro n large E inst M B K k a t rk rows hg hk tight room lim often outside size few total
  obtain ⟨G,pg,base⟩ := denseClasses ext (by omega) rk rows hg hk tight room lim K
    often outside size few total
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing
