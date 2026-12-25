module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Choosing integral thresholds at the little-o scale

Round up the two real thresholds. Keeping a factor of two on the upper
side removes rounding issues in the comparison of the two spread regimes.
-/

@[expose] public section
namespace RotaHighGirth.Growing
open Filter Asymptotics

theorem ceilWindow {x a : ℝ} (pos : 0 < a) (fits : a ≤ x) :
    x ≤ (⌈x/a⌉₊ : ℝ) * a ∧ (⌈x/a⌉₊ : ℝ) * a ≤ 2*x := by
  have one : 1 ≤ x/a := (one_le_div pos).mpr fits
  refine ⟨(div_le_iff₀ pos).mp (Nat.le_ceil _), (le_div_iff₀ pos).mp ?_⟩
  have := Nat.ceil_lt_add_one (zero_le_one.trans one)
  rw [mul_div_assoc]
  linarith

theorem logWindow {n b : ℕ} (hn : 0 < n) (lo : 1 ≤ Real.log n)
    (le : Real.log n ≤ b) : 4*n*n ≤ 2^(100*b) := by
  have two : 1/2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : 0 < (2:ℝ)⁻¹)
    rw [Real.log_inv] at h
    linarith
  suffices (4:ℝ)*n*n ≤ 2^(100*b) by exact_mod_cast this
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Real.log_pow]
  push_cast
  have hb : 1 ≤ (b:ℝ) := lo.trans le
  nlinarith only [two,le,hb,mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr two)]

/-- With y=k+1 and l=log n, choose b and h rounded up from
n/(10¹³ y l) and n/(10³⁰ y l²) respectively. -/
private theorem chooseWindows {x y l : ℝ} (hy : 1 ≤ y) (hl : 1 ≤ l)
    (large : 10^144*y^5*l^8 ≤ x) :
    ∃ b h : ℕ, y ≤ (b:ℝ) ∧ l ≤ (b:ℝ) ∧ (b:ℝ) ≤ x ∧
      10^12*(b:ℝ)*y*l ≤ x ∧ 1000*(h:ℝ)*x ≤ b*(b*y) ∧
      1000*(h:ℝ) ≤ x ∧ 10^24*y*x^3 ≤ (h:ℝ)^4 ∧ y^5 ≤ x := by
  have py : 0 < y := by linarith
  have pl : 0 < l := by linarith
  have px : 0 < x := lt_of_lt_of_le (by positivity) large
  let A := 10^13*y*l
  let D := 10^30*y*l^2
  have pa : 0 < A := by unfold A; positivity
  have pd : 0 < D := by unfold D; positivity
  have ya : y*A ≤ x := by
    apply le_trans _ large
    calc
      _ = 10^13*y^2*l^1 := by unfold A; ring
      _ ≤ _ := by gcongr <;> norm_num
  have la : l*A ≤ x := by
    apply le_trans _ large
    calc
      _ = 10^13*y^1*l^2 := by unfold A; ring
      _ ≤ _ := by gcongr <;> norm_num
  have dx : D ≤ x := by
    apply le_trans _ large
    calc
      _ = 10^30*y^1*l^2 := by unfold D; ring
      _ ≤ _ := by gcongr <;> norm_num
  let b := ⌈x/A⌉₊
  let h := ⌈x/D⌉₊
  obtain ⟨bl,bu⟩ := ceilWindow pa ((le_mul_of_one_le_left pa.le hy).trans ya)
  obtain ⟨hlow,hu⟩ := ceilWindow pd dx
  change x ≤ (b:ℝ)*A at bl
  change (b:ℝ)*A ≤ 2*x at bu
  change x ≤ (h:ℝ)*D at hlow
  change (h:ℝ)*D ≤ 2*x at hu
  refine ⟨b,h,le_of_mul_le_mul_right (ya.trans bl) pa,
    le_of_mul_le_mul_right (la.trans bl) pa,?_,?_,?_,?_,?_,?_⟩
  · have ha : 2 ≤ A := by
      unfold A
      nlinarith only [mul_le_mul hy hl (by norm_num) py.le]
    nlinarith only [bu,mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) b)]
  · unfold A at bu
    linarith only [bu,px]
  · apply le_of_mul_le_mul_right _ (sq_pos_of_pos pa)
    calc
      _ = 10^29*(h:ℝ)*x*y^2*l^2 := by unfold A; ring
      _ ≤ 5*10^29*(h:ℝ)*x*y^2*l^2 := by gcongr; norm_num
      _ = (h:ℝ)*D*x*y/2 := by unfold D; ring
      _ ≤ (2*x)*x*y/2 := by gcongr
      _ = x^2*y := by ring
      _ ≤ ((b:ℝ)*A)^2*y := by gcongr
      _ = _ := by ring
  · have hd : 2000 ≤ D := by
      unfold D
      nlinarith only [mul_le_mul hy (one_le_pow₀ hl (n := 2)) (by norm_num) py.le]
    nlinarith only [hu,mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) h)]
  · apply le_of_mul_le_mul_right _ (show 0 < D^4 by positivity)
    calc
      _ = (10^144*y^5*l^8)*x^3 := by unfold D; ring
      _ ≤ x*x^3 := mul_le_mul_of_nonneg_right large (by positivity)
      _ = x^4 := by ring
      _ ≤ ((h:ℝ)*D)^4 := by gcongr
      _ = _ := by rw [mul_pow]
  · apply le_trans _ large
    calc
      _ = 10^0*y^5*l^0 := by ring
      _ ≤ _ := by gcongr <;> norm_num

/-- Finite version of the scale comparison. All parameters of the two
cases can be chosen with an overlap in the departure threshold. -/
theorem spreadThresholds {n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k)
    (hl : 1 ≤ Real.log n)
    (small : 10^146*(k:ℝ)^5*(Real.log n)^8 ≤ n) :
    ∃ b h : ℕ, 1 ≤ b ∧ k ≤ b ∧ b ≤ n ∧ 4*n*n ≤ 2^(100*b) ∧
      10^12*(b:ℝ)*(k+1)*Real.log n ≤ n ∧ 1000*h*n ≤ b*(b*(k+1)) ∧
      1000*h ≤ n ∧ 10^24*k*n^3 ≤ h^4 ∧ k^5 ≤ n := by
  have pk : (1:ℝ) ≤ k := by exact_mod_cast hk
  have large : 10^144*((k:ℝ)+1)^5*(Real.log n)^8 ≤ n := by
    calc
      _ ≤ 10^144*(2*(k:ℝ))^5*(Real.log n)^8 := by
        gcongr
        linarith
      _ = (32*10^144)*(k:ℝ)^5*(Real.log n)^8 := by ring
      _ ≤ 10^146*(k:ℝ)^5*(Real.log n)^8 := by gcongr; norm_num
      _ ≤ n := small
  obtain ⟨b,h,kb,lb,bn,scale,overlap,narrow,spread,slow⟩ :=
    chooseWindows (by linarith [pk] : 1 ≤ (k:ℝ)+1) hl large
  have le : k ≤ b := by exact_mod_cast (show (k:ℝ) ≤ b by linarith)
  refine ⟨b,h,hk.trans le,le,by exact_mod_cast bn,logWindow hn hl lb,scale,
    by exact_mod_cast overlap,by exact_mod_cast narrow,?_,?_⟩
  · have sp : 10^24*(k:ℝ)*(n:ℝ)^3 ≤ (h:ℝ)^4 := by
      apply le_trans _ spread
      gcongr
      linarith
    exact_mod_cast sp
  have sl : (k:ℝ)^5 ≤ n := by
    apply le_trans _ slow
    gcongr
    linarith
  exact_mod_cast sl

/-- Final threshold choice for the growing-girth regime. -/
theorem eventuallySpreadThresholds (k : ℕ → ℕ)
    (pos : ∀ᶠ n in atTop, 1 ≤ k n)
    (growth : (fun n => (k n : ℝ)^5 * (Real.log n)^8) =o[atTop] (fun n => (n : ℝ))) :
    ∀ᶠ n in atTop, ∃ b h : ℕ, 1 ≤ b ∧ k n ≤ b ∧ b ≤ n ∧ 4*n*n ≤ 2^(100*b) ∧
      10^12*(b:ℝ)*(k n+1)*Real.log n ≤ n ∧ 1000*h*n ≤ b*(b*(k n+1)) ∧
      1000*h ≤ n ∧ 10^24*(k n)*n^3 ≤ h^4 ∧ (k n)^5 ≤ n := by
  have logs : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 1)
  have bound := growth.def (show 0 < (10^146 : ℝ)⁻¹ by positivity)
  filter_upwards [eventually_ge_atTop (1 : ℕ),pos,logs,bound] with n hn hk hl hb
  apply spreadThresholds hn hk hl
  change ‖(k n : ℝ)^5 * (Real.log n)^8‖ ≤ (10^146 : ℝ)⁻¹ * ‖(n:ℝ)‖ at hb
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    inv_mul_eq_div,le_div_iff₀ (by positivity)] at hb
  exact le_trans (le_of_eq (by ac_rfl)) hb

end RotaHighGirth.Growing
