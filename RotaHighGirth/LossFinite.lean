module
public import RotaHighGirth.LossCopies

/-! Explicit numerical calibration for Part G, Section 7. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}
variable {b L : ℕ} {U : Finset E}
  {A C F Y R : Fin n → Finset E} {row : E → Fin n}
  {x y : E} {S : Finset (Fin n)}

open Real

theorem numericLog (big : 10^20 ≤ n) :
    20 ≤ Real.log n ∧ (10:ℝ)^15 * (Real.log n)^2 ≤ n := by
  have n0 : (10:ℝ)^20 ≤ n := by exact_mod_cast big
  have pos : 0 < (n:ℝ) := by linarith
  have hi : (20:ℝ) ≤ Real.log n := by
    apply (Real.le_log_iff_exp_le pos).mpr
    apply le_trans _ n0
    rw [show (20:ℝ) = (↑(20:ℕ) : ℝ)*1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith [exp_one_lt_three]) _
  have low : (n:ℝ) = 10^20*Real.exp ((Real.log n-Real.log ((10:ℝ)^20))/2)^2 := by
    rw [sq,← exp_add,add_halves,Real.exp_sub,Real.exp_log pos,Real.exp_log (by norm_num)]
    ring
  have small : Real.log ((10:ℝ)^20) ≤ 180 := by
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ)<10 by norm_num)]
  have mid := Real.log_le_log (by norm_num) n0
  have up : Real.log n ≤ 200*Real.exp ((Real.log n-Real.log ((10:ℝ)^20))/2) := by
    have ex := Real.add_one_le_exp ((Real.log n-Real.log ((10:ℝ)^20))/2)
    have nonneg : 0 ≤ Real.log n - Real.log ((10:ℝ)^20) := sub_nonneg.mpr mid
    apply le_trans _ (mul_le_mul_of_nonneg_left ex (by norm_num : (0:ℝ) ≤ 200))
    exact (show ∀ x y : ℝ, y ≤ 180 → 0 ≤ x-y → x ≤ 200*((x-y)/2+1) from by intros; linarith) _ _ small nonneg
  refine ⟨hi,?_⟩
  linarith [pow_le_pow_left₀ (by linarith : 0 ≤ Real.log n) up 2,
    sq_nonneg (Real.exp ((Real.log n-Real.log ((10:ℝ)^20))/2))]

theorem numericMass (pos : 1 ≤ k) (large : 10^15*k^2 ≤ n) (big : 10^20 ≤ n) :
    10^8*(k:ℝ)*Real.log n ≤ scale n k ∧ 200*(n:ℝ)*Real.log n ≤ scale n k ^ 2 := by
  have nn : 0 < n := by omega
  obtain ⟨base,w⟩ := numericLog big
  have l : (10:ℝ)^15*(k:ℝ)^2 ≤ n := by exact_mod_cast large
  have lz : 0 ≤ Real.log n := by linarith
  have kp : (0:ℝ) < k := by positivity
  unfold scale tau
  rcases le_total 1 (Real.log n / k) with e | e
  · rw [min_eq_left e]
    have min := (le_div_iff₀ kp).mp e
    have m : 10^15 * (k:ℝ)*Real.log n ≤ n := by
      linarith [mul_le_mul_of_nonneg_right min lz]
    have x : 2*10^16*Real.log n ≤ n := by
      linarith [mul_le_mul_of_nonneg_right base lz]
    constructor
    · linarith
    linarith [mul_le_mul_of_nonneg_right x (Nat.cast_nonneg n)]
  rw [min_eq_right e]
  constructor
  · field_simp
    linarith [mul_le_mul_of_nonneg_right l lz]
  field_simp
  linarith [mul_le_mul_of_nonneg_right base (Nat.cast_nonneg (α:=ℝ) n)]


theorem numericParams (pos : 1 ≤ k) (large : 10^15*k^2 ≤ n) (big : 10^20 ≤ n) :
    Bounds n k (scale n k) (block (scale n k)) ∧
      Scale n k (block (scale n k)) (⌊Real.log n⌋₊+1) := by
  have size : 10^6*k^2 ≤ n := by omega
  have np : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  let a := scale n k
  let b := block a
  let L := ⌊Real.log n⌋₊+1
  obtain ⟨base,_⟩ := numericLog big
  obtain ⟨grow,mass⟩ := numericMass pos large big
  change 10^8*(k:ℝ)*Real.log n ≤ a at grow
  change 200*(n:ℝ)*Real.log n ≤ a^2 at mass
  have k1 : (1:ℝ) ≤ k := by exact_mod_cast pos
  have kp : (0:ℝ) < k := by linarith
  have lk : 20*(k:ℝ) ≤ k*Real.log n := by linarith [mul_le_mul_of_nonneg_left base kp.le]
  have lo : Real.log n ≤ k*Real.log n := le_mul_of_one_le_left (by linarith) k1
  have ap : 0 < a := by linarith
  have small : 10000*a ≤ n := by
    unfold a scale
    linarith [mul_le_mul_of_nonneg_right (threshold pos size).2.1 np.le]
  have low : a/2000 ≤ b := by
    unfold b block
    linarith [Nat.lt_floor_add_one (a/1000)]
  have up : (b:ℝ) ≤ a/1000 := Nat.floor_le (by positivity)
  have bound : Bounds n k a b := by
    refine ⟨by omega,by linarith,by linarith,small,by linarith,?_⟩
    linarith [mul_le_mul_of_nonneg_left low ap.le]
  have len : (L:ℝ) ≤ Real.log n + 1 := by
    unfold L
    push_cast
    exact add_le_add_left (Nat.floor_le (by linarith)) _
  refine ⟨bound,pos,size,?_,?_,?_⟩
  · exact_mod_cast (show 10000*(b:ℝ) ≤ n by linarith)
  · exact_mod_cast (show 1000*(k:ℝ)*((L:ℝ)+1) ≤ b by linarith [mul_le_mul_of_nonneg_left len kp.le])
  have max : Real.exp 1 * (k:ℝ) ≤ b := by
    linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le kp.le]
  have e : (n:ℝ) < Real.exp 1 ^ L := by
    rw [← exp_nat_mul,← Real.log_lt_iff_lt_exp np,mul_one]
    unfold L
    push_cast
    exact Nat.lt_floor_add_one _
  have p : (n:ℝ)*k^L < (b:ℝ)^L := by
    apply (mul_lt_mul_of_pos_right e (pow_pos kp L)).trans_le
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) max L
  exact_mod_cast p

theorem finiteRankLossGrid (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (loss : ∀ A ⊆ univ.biUnion B, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A)
    (pos : 1 ≤ k) (large : 10^15*k^2 ≤ n) (big : 10^20 ≤ n) :
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  obtain ⟨bounds,q⟩ := numericParams pos large big
  have np : 0 < n := by omega
  obtain ⟨P,D,h,init,clear,supply⟩ := initialGridOfBounds rk rows sep loss pos q.large bounds
  obtain ⟨row,owner⟩ := h.owner np
  have law := h.law rk rows np
  obtain ⟨O,f,bases⟩ := complete h bounds q owner law init clear supply
  exact square h owner law f bases

theorem finiteOverlapRankLossGrid (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (pos : 1 ≤ k) (size : 10^15*k^2 ≤ n) (big : 10^20 ≤ n)
    (loss : ∀ A : Finset (Fin n × E), (∀ x ∈ A, x.2 ∈ B x.1) → A.card = n →
      ((n-k : ℕ) : ℕ∞) ≤ M.eRk (Prod.snd '' (↑A : Set (Fin n × E)))) :
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  have np : 0 < n := by omega
  have count (A : Finset (Fin n × E)) (sub : A ⊆ univ.biUnion (copies B)) (sz : A.card = n) :
      ((n-k : ℕ) : ℕ∞) ≤ (M.comap (Prod.snd : Fin n × E → E)).eRk A := by
    rw [M.eRk_comap]
    refine loss A ?_ sz
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (sub hx)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact hu
  obtain ⟨G,r,c⟩ := finiteRankLossGrid (copiesRank rows np rk)
    (copiesBase rows) (copiesSeparate B) count pos size big
  exact projectGrid np G r c

end RotaHighGirth.Growing.Loss
