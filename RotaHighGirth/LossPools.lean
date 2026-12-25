module
public import RotaHighGirth.LossProduct

/-! The union of the independent pools has one unit of sampling mass
per row. The unused part of that mass controls sampling without replacement. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

open Real
variable {x a : ℝ} {K : Set E} {U : Finset E} {Ds : List (Finset E)} {m r l : ℕ}

def combined : List (Finset E) → Finset E
  | [] => ∅
  | D :: Ds => D ∪ combined Ds

def mix : List (Finset E) → E → ℝ
  | [], _ => 0
  | D :: Ds, x => (if x ∈ D then (D.card : ℝ)⁻¹ else 0) + mix Ds x

theorem mixMass (A : Finset E) (inc : combined Ds ⊆ A)
    (pools : ∀ D ∈ Ds, D.Nonempty) :
    mass A (mix Ds) = Ds.length := by
  induction Ds with
  | nil => simp [mass,mix]
  | cons D Ds ih =>
    rw [combined,union_subset_iff] at inc
    have p : (D.card:ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr (pools D (by simp))).ne'
    unfold mass
    simp only [mix,sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr inc.1,
      sum_const,nsmul_eq_mul,mul_inv_cancel₀ p]
    rw [← mass,ih inc.2 (fun A h => pools A (List.mem_cons_of_mem _ h))]
    simp [add_comm]

theorem mixBad (K : Set E) (A : Finset E) (inc : combined Ds ⊆ A) :
    mass (misses A K) (mix Ds) = omission Ds K := by
  induction Ds with
  | nil => simp [mass,mix,omission]
  | cons D Ds ih =>
    rw [combined,union_subset_iff] at inc
    have eq : (misses A K).filter (fun x => x ∈ D) = misses D K := by
      ext x
      simp only [misses,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨inc.1 h.1,h.2⟩,h.1⟩⟩
    unfold mass
    simp only [mix,sum_add_distrib,← sum_filter,eq,sum_const,nsmul_eq_mul]
    rw [← mass,ih inc.2]
    simp [omission,div_eq_mul_inv]

theorem mixZero (x : E) (absent : ∀ D ∈ Ds, x ∉ D) : mix Ds x = 0 := by
  induction Ds with
  | nil => rfl
  | cons D Ds ih =>
    simp [mix,absent D (by simp),ih (fun A h => absent A (List.mem_cons_of_mem _ h))]

theorem mixSmall (hm : 0 < m) (dis : Ds.Pairwise Disjoint)
    (size : ∀ D ∈ Ds, m ≤ 2*D.card) (x : E) :
    0 ≤ mix Ds x ∧ mix Ds x ≤ 2/(m:ℝ) := by
  induction Ds with
  | nil => exact ⟨le_rfl,by positivity⟩
  | cons D Ds ih =>
    obtain ⟨sep,pair⟩ := List.pairwise_cons.mp dis
    by_cases h : x ∈ D
    · have z := mixZero (Ds:=Ds) x (fun A ha => disjoint_left.mp (sep A ha) h)
      simp only [mix,h,↓reduceIte,z,add_zero]
      refine ⟨by positivity,?_⟩
      have bound := size D (by simp)
      have dc : (0:ℝ) < D.card := by exact_mod_cast (by omega : 0 < D.card)
      rw [← one_div,div_le_div_iff₀ dc (by positivity),one_mul]
      exact_mod_cast bound
    simpa only [mix,h,↓reduceIte,zero_add] using
      ih pair (fun A ha => size A (List.mem_cons_of_mem _ ha))

theorem mixedPool (hm : 0 < m) (dis : Ds.Pairwise Disjoint)
    (size : ∀ D ∈ Ds, m ≤ 2*D.card)
    (len : 99*n ≤ 100*Ds.length) (hn : 0 < n) (take : 100*l ≤ 11*n) :
    Pool (combined Ds) (mix Ds) l (2/m) := by
  have p (D) (h : D ∈ Ds) : D.Nonempty :=
    card_pos.mp (by have := size D h; omega)
  refine ⟨by positivity,fun x _ => (mixSmall hm dis size x).1,
    fun x _ => (mixSmall hm dis size x).2,?_⟩
  rw [mixMass _ Subset.rfl p,← mul_div_assoc,div_lt_iff₀ (by positivity)]
  exact_mod_cast (show l * 2 < Ds.length * m by nlinarith)

theorem mixedLower (hm : 0 < m) (s : ℕ) (len : 99*n ≤ 100*Ds.length)
    (take : 100*l ≤ 11*n) (slack : 100*s ≤ n)
    (pools : ∀ D ∈ Ds, D.Nonempty)
    (hx : 0 ≤ x)
    (few : omission Ds K ≤ (Ds.length:ℝ)*(1-exp (-2*x)))
    (hits : (Ds.length:ℝ) - s ≤ m*((Ds.length:ℝ)-omission Ds K)) :
    mass (misses (combined Ds) K) (mix Ds) ≤
      (1-exp (-4*x))*(mass (combined Ds) (mix Ds) - l*(2/m)) := by
  rw [mixMass _ Subset.rfl pools,mixBad _ _ Subset.rfl]
  let q := exp (-2*x)
  have q1 : q ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have q0 : 0 ≤ q := (exp_pos _).le
  have a : 2*(l:ℝ)*2 ≤ (Ds.length:ℝ) - s := by
    rw [le_sub_iff_add_le]
    exact_mod_cast (show 2*l*2 + s ≤ Ds.length by omega)
  have cap : 2*(l:ℝ)*(2/m) ≤ (Ds.length:ℝ) - omission Ds K := by
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),mul_comm _ (m:ℝ)]
    exact a.trans hits
  have eq : exp (-4*x) = q^2 := by unfold q; rw [← exp_nat_mul]; norm_num; ring_nf
  rw [eq]
  have share : (Ds.length:ℝ)*q ≤ (Ds.length:ℝ)-omission Ds K := by unfold q; linarith
  have f : (1-q^2)*(l*(2/(m:ℝ))) ≤ (1-q^2)*((Ds.length:ℝ)-omission Ds K)/2 := by
    nlinarith only [mul_le_mul_of_nonneg_left cap (show 0 ≤ 1-q^2 by nlinarith)]
  have g := mul_le_mul_of_nonneg_left share (show 0 ≤ 1+q^2 by positivity)
  nlinarith only [f,g,mul_nonneg (mul_nonneg (Nat.cast_nonneg Ds.length) q0) (sq_nonneg (1-q))]

end RotaHighGirth.Growing.Loss
