module
public import RotaSmallExcess.Adapter
public import RotaSmallExcess.Routes
public import RotaSmallExcess.Frequency
public import BKLOT.Thm11

@[expose] public section

namespace RotaSmallExcess
open Finset SimpleGraph
open scoped Classical

private theorem countFilter {V : Type} [Fintype V] (p : V → Prop) [DecidablePred p] :
    (univ.filter p).card = num p := by
  rw [card_filter,num_sum]
  apply sum_congr rfl
  intro v _
  by_cases h : p v <;> simp [h]

/-- Use the stronger Allsop–Bowtell–Lesgourgues–Petrova fractional bound
via the formalized Barber–Kühn–Lo–Osthus–Taylor transfer. -/
theorem densityOfCor16 (h : BKLOT.Cor16 (769 / 1000 - 1 / 20000))
    {δ : ℝ} (hd : δ < 1/5) : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ AtDensity δ N₀ := by
  obtain ⟨N,exactGraph⟩ := h (1-δ - (769/1000 - 1/20000)) (by linarith)
  refine ⟨N+1,by omega,Adapter.convertThreshold ?_⟩
  intro V _ _ G part n large proper div size bound
  have dense : BKLOT.IsDenseDivisible G part n
      (769/1000 - 1/20000 + (1-δ - (769/1000 - 1/20000))) := by
    refine ⟨proper, ?_, ?_, ?_⟩
    · intro v
      unfold ABLP.degTo
      rw [countFilter,countFilter]
      exact div v
    · intro i
      rw [countFilter]; exact size i
    · intro v i hi
      rw [countFilter]
      rw [num_ext (q := fun u => G.Adj v u ∧ part u = i) (fun _ => and_comm)]
      convert bound v i hi using 1
      ring
  obtain ⟨D,cl,sep,cover⟩ := exactGraph V G part n (by omega) dense
  refine ⟨D,fun t ht => mem_cliqueFinset_iff.mp (cl ht), sep,?_⟩
  intro u v huv
  obtain ⟨t,ht,hm⟩ := cover s(u,v) (mem_edgeFinset.mpr huv)
  have edge := (mem_filter.mp hm).2
  exact ⟨t,ht,edge u (by simp),edge v (by simp)⟩

/-- Section 3, external decomposition proposition, for the full range of δ.
The stronger fractional input also covers the smaller interval δ < 1/25. -/
theorem externalDensity {δ : ℝ} (hd : δ < 1/5) : ∃ N₀ : ℕ, 1 ≤ N₀ ∧ AtDensity δ N₀ :=
  densityOfCor16 BKLOT.cor16_ablp hd

/-- Exact integer specialization for the 2% argument. -/
theorem thresholdOfCor16 (h : BKLOT.Cor16 (769 / 1000 - 1 / 20000)) :
    ∃ N₀, TriangleThreshold N₀ := by
  obtain ⟨N,_,ext⟩ := densityOfCor16 h (δ := 199/1000) (by norm_num)
  refine ⟨N,?_⟩
  intro X Y Z _ _ _ G a b c D ha hb hn hd balanced
  apply ext G a b c D ha hb hn _ balanced
  have real : (801 : ℝ) * num c ≤ 1000 * D := by exact_mod_cast hd
  linarith

/-- Theorem 1.1. The starting rank is uniform in the matroid and the input bases. -/
theorem rotaSmallExcess :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      50 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 51*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  obtain ⟨N₀,ext⟩ := thresholdOfCor16 BKLOT.cor16_ablp
  exact ⟨2*N₀+1,fun _ hn {_} => setsOfThreshold ext hn⟩

/-- The 1% conclusion of Corollary 4.2, via placement alone. -/
theorem onePercent :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      100 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 101*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  obtain ⟨N,pos,ext⟩ := externalDensity (δ := 19/100) (by norm_num)
  exact ⟨2*N+1,fun _ hn => onePercentViaPlacement ext pos hn⟩

/-- The 0.08% conclusion of Corollary 4.3, via placement alone. -/
theorem eightBasisPoints :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      1250 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 1251*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  obtain ⟨N,pos,ext⟩ := externalDensity (δ := 3999/100000) (by norm_num)
  exact ⟨2*N+1,fun _ hn => earlierViaPlacement ext pos hn⟩

/-- Lin's frequency hypothesis also implies the grid conclusion. -/
theorem frequencyCriterion :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      10000 * (rareLabels M B).ncard ≤ n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  obtain ⟨N,hN⟩ := rotaSmallExcess
  refine ⟨N+1,?_⟩
  intro n hn E M B rank base rare
  exact hN n (by omega) M B rank base (rareImpliesTwoPercent M B (by omega) rank base rare)

end RotaSmallExcess
