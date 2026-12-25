module
public import RotaHighGirth.FProfile

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation RotaSmallExcess
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n m t N : ℕ}
variable {B : Fin n → Finset E} {H : Finset E}


variable {k : ℕ}

/-- The precise fixed-column problem used by the concentrated branch. -/
def PlacementStep (M : Matroid E) (n k : ℕ) : Prop :=
  ∀ {m t : ℕ} (dim : m+t=n) (A : Fin m → Finset E) (D : Fin t → Finset E)
    (H : Finset E), 0 < t → 10^10*t ≤ n →
    (∀ i, M.IsBase (A i)) → (∀ i, M.IsBase (D i)) →
    (∀ i, (A i \ H).card ≤ n/10^6) →
    (∀ i, 60*(k+t) < (D i \ H).card) →
    (∀ x ∉ H, freq A x + 30*(n/10^6) ≤ n) →
    (∀ x ∉ H, (univ.filter fun i => x ∈ D i).card ≤ (univ.filter fun i => x ∉ A i).card) →
    LockedPartition M (fun i => Fin.append A D (Fin.cast dim.symm i)) H m

/-- Turn the sorted rows into the two input families for the exceptional search. -/
theorem sortedRecovery (ext : TriangleThreshold N) (high : 2*N ≤ n)
    (large : 10^10 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (dim : m+t=n) (tk : 10^10*t ≤ n) (kk : 10^10*k ≤ n)
    (heavy : ∀ x ∈ H, n-n/1000 ≤ freq B x)
    (light : ∀ x ∉ H, freq B x < n-n/1000)
    (sorted : ∀ i, (B i \ H).card ≤ n/10^6 ↔ i.val < m)
    (step : PlacementStep M n k) : Full M B := by
  by_cases z : t = 0
  · apply regularRange ext high (by omega) rk rows (H := H)
    · intro x hx
      have := heavy x hx
      omega
    intro i
    have := (sorted i).mpr (by omega)
    omega
  subst n
  let A (i : Fin m) := B (Fin.castAdd t i)
  let D (i : Fin t) := B (Fin.natAdd m i)
  have eq : (fun i => Fin.append A D (Fin.cast (Eq.refl (m+t)) i)) = B := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro a
      simp [A]
    intro a
    simp [D]
  have bound (x) (hx : x ∉ H) : freq A x + freq D x < m+t-(m+t)/1000 := by
    rw [← splitFreq (rfl : m+t=m+t),eq]
    exact light x hx
  have locked : LockedPartition M B H m := by
    have p := step rfl A D H (by omega) tk (fun _ => rows _) (fun _ => rows _)
    rw [eq] at p
    apply p
    · intro i
      exact (sorted _).mpr i.isLt
    · intro i
      have h : ¬(D i \ H).card ≤ (m+t)/10^6 :=
        fun h => (by simpa using (sorted (Fin.natAdd m i)).mp h : False)
      omega
    · intro x hx
      have := bound x hx
      omega
    intro x hx
    have split : freq A x + (univ.filter fun i => x ∉ A i).card = m := by
      unfold freq
      rw [card_filter_add_card_filter_not,card_univ,Fintype.card_fin]
    have := bound x hx
    change freq D x ≤ _
    omega
  apply locked.recover ext high (by omega) rk rows rfl (by omega) heavy
  intro i hi
  have := (sorted i).mpr hi
  omega

theorem concentratedRecovery [Fintype E] (ext : TriangleThreshold N) (high : 2*N ≤ n)
    (large : 10^10 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (kk : 10^10*k ≤ n)
    (U : Finset E) (size : U.card = n)
    (cost : 10^25 * (∑ i, (B i \ U).card) ≤ n^2)
    (step : PlacementStep M n k) : Full M B := by
  let H := univ.filter fun x => n-n/1000 ≤ freq B x
  obtain ⟨m,t,dim,cnt,e,sorted⟩ := regularFirst (fun i => (B i \ H).card ≤ n/10^6)
  have tk : 10^10*t ≤ n := by
    rw [cnt]
    exact exceptionalCount (by omega) (fun i => baseSize rk (rows i)) U size cost
  apply undoRows e
  refine sortedRecovery ext high large rk (fun i => rows _) dim tk kk (H := H) ?_ ?_ sorted step
  · intro x hx
    rw [freqPerm]
    exact (mem_filter.mp hx).2
  intro x hx
  rw [freqPerm]
  exact lt_of_not_ge (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))

end RotaHighGirth.Growing
