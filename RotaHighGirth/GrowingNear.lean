module
public import RotaHighGirth.GrowingAsymptotic
public import RotaHighGirth.GrowingLowSpread
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# A large girth deficit near an arbitrary reference set

The mean bound allows individual rows to miss the entire reference set.
Its elements can be any parallel classes and need not form a basis.
-/

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid Filter Asymptotics
open scoped Classical

/-- Round up n/(10¹³ (k+1) log n). Unlike the unrestricted overlap
dichotomy, we only require this parameter to dominate log n. -/
theorem meanThreshold {n k d : ℕ} (hn : 0 < n) (hl : 1 ≤ Real.log n)
    (lim : 10^26*((k:ℝ)+1)*(d+1)*(Real.log n)^2 ≤ n) :
    ∃ b : ℕ, 1 ≤ b ∧ b ≤ n ∧ 4*n*n ≤ 2^(100*b) ∧
      10^12*(b:ℝ)*(k+1)*Real.log n ≤ n ∧ n*d ≤ b*(b*(k+1)) := by
  let A : ℝ := 10^13*((k:ℝ)+1)*Real.log n
  have pl : 0 < Real.log n := by linarith only [hl]
  have pa : 0 < A := by unfold A; positivity
  have pn : (0:ℝ) < n := by exact_mod_cast hn
  have fits : Real.log n * A ≤ n := by
    apply le_trans _ lim
    calc
      _ = 10^13*((k:ℝ)+1)*1*(Real.log n)^2 := by unfold A; ring
      _ ≤ _ := by gcongr <;> norm_num
  let b := ⌈(n:ℝ)/A⌉₊
  obtain ⟨lo,hi⟩ := ceilWindow pa ((le_mul_of_one_le_left pa.le hl).trans fits)
  change (n:ℝ) ≤ (b:ℝ)*A at lo
  change (b:ℝ)*A ≤ 2*n at hi
  have lb := le_of_mul_le_mul_right (fits.trans lo) pa
  have pb : 1 ≤ b := by exact_mod_cast hl.trans lb
  refine ⟨b,pb,?_,logWindow hn hl lb,?_,?_⟩
  · have ha : 2 ≤ A := by
      unfold A
      nlinarith only [mul_le_mul (show (1:ℝ) ≤ k+1 by simp) hl (by norm_num)
        (show (0:ℝ) ≤ k+1 by positivity)]
    have bn : (b:ℝ) ≤ n := by
      nlinarith only [hi,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) b)]
    exact_mod_cast bn
  · unfold A at hi
    linarith only [hi,pn]
  · suffices (n:ℝ)*d ≤ (b:ℝ)*(b*(k+1)) by exact_mod_cast this
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos pa)
    calc
      _ = (10^26*((k:ℝ)+1)*d*(Real.log n)^2)*n*(k+1) := by unfold A; ring
      _ ≤ (10^26*((k:ℝ)+1)*(d+1)*(Real.log n)^2)*n*(k+1) := by gcongr; simp
      _ ≤ (n:ℝ)*n*(k+1) := by gcongr
      _ ≤ ((b:ℝ)*A)*((b:ℝ)*A)*(k+1) := by gcongr
      _ = _ := by ring

/-- Bounds on missing copies imply the mean departure estimate. -/
theorem departuresOfFrequency {E : Type*} [DecidableEq E] {n d : ℕ}
    {R : Fin n → Finset E} {K : Finset E} (sz : K.card = n)
    (rows : ∀ i, (R i).card ≤ n) (often : ∀ x ∈ K, n ≤ freq R x + d) :
    (∑ i, (R i \ K).card) ≤ n*d := by
  have low := sum_le_sum (s := K) often
  rw [sum_add_distrib, ← sumFrequency, sum_const, sum_const, sz, Nat.nsmul_eq_mul,
    Nat.nsmul_eq_mul] at low
  have high := sum_le_sum (s := univ) fun i _ =>
    (card_sdiff_add_card_inter (R i) K).trans_le (rows i)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at high
  simp only [inter_comm K] at low
  omega

/-- A uniform inequality with explicit dependence on k and the mean d. -/
theorem meanGrid :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ k d : ℕ,
    10^26*((k:ℝ)+1)*(d+1)*(Real.log n)^2 ≤ n →
    ∀ {E : Type*} [DecidableEq E] (M : Matroid E) (B : Fin n → Finset E)
      (K : Finset (Set E)), M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard) →
    K.card ≤ n →
    (∑ i, ((B i).image (fun x => M.closure {x}) \ K).card) ≤ n*d →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨N,grid⟩ := lowSpreadGrid
  have logs : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  obtain ⟨N',log⟩ := eventually_atTop.1 logs
  refine ⟨max (max N N') 1,?_⟩
  intro n large k d lim E inst M B K rk rows girth sz cost
  obtain ⟨b,pos,le,power,scale,total⟩ := meanThreshold (by omega) (log n (by omega)) lim
  exact grid n (by omega) M B K k b rk rows girth sz pos le power scale (cost.trans total)

/-- Above a uniform rank threshold the expressed growth hypothesis applies
to arbitrary families, with the actual entries returned in the answer. -/
theorem nearGrid (k d : ℕ → ℕ)
    (growth : (fun n => ((k n : ℝ)+1)*((d n : ℝ)+1)*(Real.log n)^2)
      =o[atTop] (fun n => (n:ℝ))) :
    ∀ᶠ n in atTop, ∀ {E : Type*} [DecidableEq E] (M : Matroid E) (B : Fin n → Finset E)
      (K : Finset (Set E)), M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k n+1 : ℕ) ≤ C.encard) →
    K.card = n →
    (∀ x ∈ K, n ≤ (univ.filter fun i => x ∈ (B i).image (fun e => M.closure {e})).card + d n) →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨N,grid⟩ := meanGrid
  have bound := growth.def (show 0 < (10^26 : ℝ)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop N,bound] with n large h
  intro E inst M B K rk rows girth sz often
  apply grid n large (k n) (d n) _ M B K rk rows girth sz.le
  · exact departuresOfFrequency sz (fun i => card_image_le.trans_eq (baseSize rk (rows i))) often
  change ‖((k n : ℝ)+1)*((d n : ℝ)+1)*(Real.log n)^2‖ ≤ (10^26 : ℝ)⁻¹ * ‖(n:ℝ)‖ at h
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity)] at h
  exact le_trans (le_of_eq (by ac_rfl)) h

/-- The concrete powers leave one twelfth of a power of n for log squared. -/
theorem nearPowersGrowth :
    (fun n : ℕ => ((⌊(n:ℝ)^(2/3:ℝ)⌋₊ : ℝ)+1) *
      ((⌊(n:ℝ)^(1/4:ℝ)⌋₊ : ℝ)+1)*(Real.log n)^2) =o[atTop] (fun n => (n:ℝ)) := by
  refine isLittleO_iff.mpr ?_
  intro ε ep
  have little := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/12 by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have steps := little.def (show 0 < ε/4 by positivity)
  filter_upwards [eventually_ge_atTop (1:ℕ),steps] with n hn step
  have one : (1:ℝ) ≤ n := by exact_mod_cast hn
  have np : (0:ℝ) < n := by linarith
  have cp (p : ℝ) (hp : 0 ≤ p) : (⌊(n:ℝ)^p⌋₊ : ℝ)+1 ≤ 2*(n:ℝ)^p := by
    linarith only [Real.one_le_rpow one hp, Nat.floor_le (show 0 ≤ (n:ℝ)^p by positivity)]
  change ‖(Real.log n)^(2:ℝ)‖ ≤ ε/4 * ‖(n:ℝ)^(1/12:ℝ)‖ at step
  rw [Real.rpow_two,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)] at step
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2*(n:ℝ)^(2/3:ℝ)) * (2*(n:ℝ)^(1/4:ℝ)) * (ε/4 * (n:ℝ)^(1/12:ℝ)) := by
      gcongr
      · exact cp _ (by norm_num)
      · exact cp _ (by norm_num)
    _ = ε * ((n:ℝ)^(2/3:ℝ) * (n:ℝ)^(1/4:ℝ) * (n:ℝ)^(1/12:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add np,← Real.rpow_add np,show (2/3:ℝ)+1/4+1/12 = 1 by norm_num,
        Real.rpow_one]

/-- For sufficiently large n, each of n labels may be missing from up to
floor(n^(1/4)) rows. Girth is tested after identification of the used
parallel classes and a deficit of floor(n^(2/3)) is allowed. -/
theorem nearPowersGrid :
    ∀ᶠ n : ℕ in atTop, ∀ {E : Type*} [DecidableEq E] (M : Matroid E) (B : Fin n → Finset E)
      (K : Finset (Set E)), M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C →
        (n-⌊(n:ℝ)^(2/3:ℝ)⌋₊+1 : ℕ) ≤ C.encard) →
    K.card = n →
    (∀ x ∈ K, n ≤ (univ.filter fun i => x ∈ (B i).image (fun e => M.closure {e})).card +
      ⌊(n:ℝ)^(1/4:ℝ)⌋₊) →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) :=
  nearGrid (fun n => ⌊(n:ℝ)^(2/3:ℝ)⌋₊) (fun n => ⌊(n:ℝ)^(1/4:ℝ)⌋₊) nearPowersGrowth

end RotaHighGirth.Growing
