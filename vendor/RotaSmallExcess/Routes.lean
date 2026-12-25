module
public import RotaSmallExcess.Cutoff
public import RotaSmallExcess.Statements
public import RotaSmallExcess.FrequencyTest

/-! Placement-only routes for the two smaller excess bounds. -/

@[expose] public section
namespace RotaSmallExcess

variable {n q N₀ : ℕ} {δ : ℝ}

private theorem placementOnly (external : AtDensity δ N₀) (hδ : δ < 1/5) (pos : 1 ≤ N₀)
    (large : 2*N₀+1 ≤ n)
    (cut : ∀ d : ℕ → ℕ, Antitone d → (∑ i ∈ Finset.range (n+q), d i) = q*n → WorksAt n q d δ) :
    GridFromLabels n q := by
  intro Z _ M B base rows used nz
  obtain ⟨e,d,mono,total,hdef⟩ := sortDeficits (Fintype.card_fin _) nz rows
  obtain ⟨k,hk,hk',dk,dd⟩ := cut d mono total
  obtain ⟨C,T,targets,freq,init⟩ := placement M B (by omega) base rows used (early e k)
    (by rw [num_early e (by omega)]; omega)
  have cols (j : Fin n) : num (C j) = n := by
    have h := (targets j).encard_eq_encard_of_isBase (base ⟨0,by omega⟩)
    rw [num_encard,num_encard,rows] at h
    exact_mod_cast h
  have high (l : Z) (hl : ¬early e k l) : n ≤ num (fun i => B i l) + d k := by
    have := mono (show k ≤ (e l).val from Nat.le_of_not_gt hl)
    have := hdef l
    omega
  obtain ⟨V,hV,_⟩ := init.frequencyTest external hδ pos (Fintype.card_fin _) (Fintype.card_fin _)
    nz rows cols freq (num_early e (by omega)) high hk (by omega) dk dd
  obtain ⟨f,hf,hb,hinj,hj⟩ := hV.read (by simp [rows])
  exact ⟨f,hf,fun j => (hb j).symm ▸ targets j,hinj,hj⟩

/-- At one percent, the 81% density input suffices after the initial placement. -/
theorem onePercentViaPlacement (ext : AtDensity (19/100) N₀) (pos : 1 ≤ N₀)
    (large : 2*N₀+1 ≤ n) : ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      100 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 101*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  intro E
  apply setGridFromLabels (a := 100) _ (by omega)
  intro q hq
  exact placementOnly ext (by norm_num) pos large
    (fun d mono total => onePercentCutoff (by omega) d mono total hq)

/-- At 0.08%, the weaker graph theorem requiring 96.001% density suffices. -/
theorem earlierViaPlacement (ext : AtDensity (3999/100000) N₀) (pos : 1 ≤ N₀)
    (large : 2*N₀+1 ≤ n) : ∀ {E : Type*} (M : Matroid E) (B : Fin n → Set E),
      M.eRank = n → (∀ i, M.IsBase (B i)) →
      1250 * ((fun x => M.closure {x}) '' (⋃ i, B i)).ncard ≤ 1251*n →
      ∃ f : Fin n → Fin n → E,
        (∀ i, Function.Injective (f i) ∧ Set.range (f i) = B i) ∧
        (∀ j, Function.Injective (fun i => f i j) ∧ M.IsBase (Set.range (fun i => f i j))) := by
  intro E
  apply setGridFromLabels (a := 1250) _ (by omega)
  intro q hq
  exact placementOnly ext (by norm_num) pos large
    (fun d mono total => earlierCutoff (by omega) d mono total hq)

end RotaSmallExcess
