module

public import RotaHighGirth.Spread
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.FieldSimp

/-!
# A deterministic alternative to the sampling argument of Lemma 5.1

Assign each label one of k colors, balancing each color in each row
using an exponential potential. A column can then forbid two colors.
Repeating blocks of all ordered pairs of colors gives simultaneous
omissions for every pair of light labels, without probabilistic assumptions.
-/
@[expose] public section
noncomputable section
open Finset Real
namespace RotaHighGirth.Reserve
variable {E : Type*} [DecidableEq E] {n h k : ℕ}

def load (R S : Finset E) (f : E → Fin k) (i : Fin k) :=
  ((R ∩ S).filter (fun e => f e = i)).card

def energy (R S : Finset E) (f : E → Fin k) (i : Fin k) : ℝ :=
  exp ((load R S f i : ℝ) + 2 / k * (R \ S).card)

/-- One new label is tested against each color. The average potential
of any row and any color does not increase. -/
theorem step (R S : Finset E) {e : E} (he : e ∉ S) (f : E → Fin k) (i : Fin k) :
    (∑ j, energy R (insert e S) (Function.update f e j) i) ≤ k * energy R S f i := by
  have hk : (0 : ℝ) < k := Nat.cast_pos.mpr (Nat.zero_lt_of_lt i.isLt)
  have he' (j : Fin k) : ((R ∩ insert e S).filter fun a => Function.update f e j a = i) =
      if e ∈ R ∧ j = i then insert e ((R ∩ S).filter fun a => f a = i)
      else ((R ∩ S).filter fun a => f a = i) := by
    ext a
    by_cases ha : a = e
    · subst a
      split <;> simp_all
    · split <;> simp [ha]
  by_cases hr : e ∈ R
  · have loss : (R \ insert e S).card + 1 = (R \ S).card := by
      have eq : R \ insert e S = (R \ S).erase e := by ext; simp; tauto
      rw [eq,card_erase_add_one (mem_sdiff.mpr ⟨hr,he⟩)]
    have hc : ((R \ insert e S).card : ℝ) + 1 = (R \ S).card := by exact_mod_cast loss
    have hver (j : Fin k) :
        exp (2 / k) * energy R (insert e S) (Function.update f e j) i =
          energy R S f i * (1 + if j = i then exp 1 - 1 else 0) := by
      unfold energy load
      rw [he',← exp_add]
      have hnot : e ∉ ((R ∩ S).filter fun a => f a = i) := by simp [he]
      by_cases h : j = i
      · simp only [hr,h,and_self,ite_true,card_insert_of_notMem hnot,Nat.cast_add,
          Nat.cast_one,add_sub_cancel]
        rw [← exp_add]
        congr 1
        rw [← hc];ring
      · simp only [h, and_false,ite_false,add_zero,mul_one,← hc]
        congr 1
        ring
    apply le_of_mul_le_mul_left _ (exp_pos (2 / k))
    rw [mul_sum,sum_congr rfl (fun j _ => hver j),← mul_sum,sum_add_distrib]
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,sum_ite_eq',
      mem_univ,ite_true]
    rw [mul_left_comm (exp _),mul_comm (exp _), mul_comm (k : ℝ), mul_assoc, mul_comm (exp _)]
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (2 / k)) hk.le
    rw [mul_add,mul_div_cancel₀ _ hk.ne',mul_one] at h
    have h1 := exp_one_lt_three
    exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le
  · have eq : R \ insert e S = R \ S := by
      ext a
      by_cases h : a = e <;> simp [h,hr]
    simp only [energy,load,eq,he',hr,false_and,ite_false]
    simp

theorem colorPotential (B : Fin n → Finset E) (size : ∀ i, (B i).card = n)
    (S : Finset E) (hk : 0 < k) :
    ∃ f : E → Fin k, (∑ i, ∑ l, energy (B i) S f l) ≤
      n * (k * exp (2 / k * n)) := by
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⟨0,hk⟩,?_⟩
    simp [energy,load,size]
  | insert e S he ih =>
    obtain ⟨f,hf⟩ := ih
    let g := fun j => ∑ i, ∑ l, energy (B i) (insert e S) (Function.update f e j) l
    have avg : ∑ j, g j ≤ k * ∑ i, ∑ l, energy (B i) S f l := by
      unfold g
      rw [sum_comm,mul_sum]
      apply sum_le_sum
      intro i _
      rw [sum_comm,mul_sum]
      exact sum_le_sum fun l _ => step _ _ he f l
    obtain ⟨j,_,hmin⟩ := exists_min_image univ g ⟨⟨0,hk⟩,mem_univ _⟩
    refine ⟨Function.update f e j,le_trans ?_ hf⟩
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr hk : (0:ℝ) < k)
    exact le_trans (by simpa using sum_le_sum hmin) avg


variable {B : Fin n → Finset E}

theorem large (p : Parameters B h) : 400000000000000 ≤ h := by
  have hh := p.big
  have hh4 : 0 < h^4 := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ hh4
  have h1 := Nat.pow_le_pow_left p.small 4
  nlinarith only [h1,p.power]

theorem cube (p : Parameters B h) : 400*n^2 ≤ h^3 := by
  have hh := p.big
  have hp := p.small
  have hh2 : 0 < h^2 := Nat.pow_pos (by omega)
  apply Nat.le_of_mul_le_mul_right _ hh2
  have h1 := Nat.pow_le_pow_left (show h ≤ n by omega) 2
  have h2 := Nat.mul_le_mul_left (n^2) h1
  nlinarith only [h2,p.power]

theorem energy_bound (p : Parameters B h) (hk : 5*n ≤ k*h) (hk' : k ≤ n) :
    (n : ℝ) * (k * exp (2 / k * n)) ≤ exp (h / 2) := by
  have hh := large p
  have hn := p.small
  have hpos : (0:ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr (by
    by_contra! h'; rw [Nat.eq_zero_of_le_zero h',zero_mul] at hk; omega)
  have hbound : (2:ℝ) / k * n ≤ 2 * h / 5 := by
    have h₁ : 5 * (n:ℝ) ≤ k*h := by exact_mod_cast hk
    rw [div_mul_eq_mul_div,div_le_iff₀ hk0]
    linarith
  have hprod : (n:ℝ) * k ≤ (h : ℝ)^3 := by
    exact_mod_cast (Nat.mul_le_mul_left n hk').trans (by nlinarith only [cube p,Nat.zero_le (n^2)])
  have hpoly : (h : ℝ)^3 ≤ exp (h/10) := by
    have h1 : (2560000:ℝ) ≤ h := by exact_mod_cast (show 2560000 ≤ h by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hpos.le 3)
    calc
      _ ≤ ((h:ℝ)/40)^4 := by nlinarith only [h2]
      _ ≤ (exp (h/40))^4 := by
        apply pow_le_pow_left₀ (by positivity)
        linarith [add_one_le_exp ((h:ℝ)/40)]
      _ = _ := by rw [← Real.exp_nat_mul];congr 1;norm_num;ring
  rw [← mul_assoc]
  calc
    _ ≤ exp (h/10) * exp (2*h/5) := mul_le_mul (hprod.trans hpoly) (exp_le_exp.mpr hbound)
      (exp_pos _).le (exp_pos _).le
    _ = _ := by rw [← exp_add];congr 1;ring

theorem color (p : Parameters B h) (size : ∀ i, (B i).card = n)
    (hk : 5*n ≤ k*h) (hk' : k ≤ n) :
    ∃ f : E → Fin k, ∀ i j, 2 * ((B i).filter fun e => f e = j).card ≤ h := by
  have hh := p.big
  have hs := p.small
  have hk0 : 0 < k := by by_contra! h';rw [Nat.eq_zero_of_le_zero h',zero_mul] at hk;omega
  let U := univ.biUnion B
  obtain ⟨f,hf⟩ := colorPotential B size U hk0
  refine ⟨f,fun i j => ?_⟩
  have lower (i : Fin n) (j : Fin k) : 0 ≤ energy (B i) U f j := (exp_pos _).le
  have a : energy (B i) U f j ≤ exp (h/2) :=
    (single_le_sum (fun l _ => lower i l) (mem_univ j)).trans
      ((single_le_sum (fun i _ => sum_nonneg (fun l _ => lower i l)) (mem_univ i)).trans
        (hf.trans (energy_bound p hk hk')))
  have hsub : B i ⊆ U := fun e he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  rw [energy,load,inter_eq_left.mpr hsub,sdiff_eq_empty_iff_subset.mpr hsub,
    card_empty,Nat.cast_zero,mul_zero,add_zero,exp_le_exp] at a
  rw [mul_comm]
  exact_mod_cast (le_div_iff₀ (show (0:ℝ) < 2 by norm_num)).mp a

/-- Number of colors and number of repetitions of each ordered pair. -/
theorem blocks (p : Parameters B h) :
    ∃ k r : ℕ, 5*n ≤ k*h ∧ k ≤ n ∧ k*k*r ≤ h ∧ h^3 ≤ 32*n^2*r := by
  let k := 5*n/h + 1
  let r := h^3/(32*n^2)+1
  have hh := large p
  have hs := p.small
  have hn : 0 < n := by omega
  have hn2 : 0 < n^2 := Nat.pow_pos hn
  have hp : 0 < h := by omega
  have hk : 5*n ≤ k*h := by
    rw [mul_comm k];exact (Nat.lt_mul_div_succ _ hp).le
  have hk' : k*h ≤ 5*n+h := by
    unfold k;rw [add_mul,one_mul]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hr : 32*n^2*r ≤ h^3+32*n^2 := by
    unfold r;rw [mul_add,mul_one,mul_comm (32*n^2)]
    exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
  have hk1 : k ≤ n := by
    apply Nat.le_of_mul_le_mul_right _ hp
    nlinarith only [hk',hs,Nat.mul_le_mul_left n (show 6 ≤ h by omega)]
  refine ⟨k,r,hk,hk1,?_,(Nat.lt_mul_div_succ _ (show 0 < 32*n^2 by positivity)).le⟩
  have hk2 : k^2*h^2 ≤ 26*n^2 := by
    have he := Nat.pow_le_pow_left (show 1000*(k*h) ≤ 5001*n by omega) 2
    nlinarith only [he,Nat.zero_le (n^2)]
  apply Nat.le_of_mul_le_mul_right _ (Nat.mul_pos hn2 (Nat.pow_pos hp (n := 2)))
  have a := Nat.mul_le_mul_right (n^2*r) hk2
  have b := Nat.mul_le_mul_left (n^2) hr
  have d := Nat.mul_le_mul_left (n^2) (cube p)
  nlinarith only [a,b,d,Nat.zero_le (n^4)]

end RotaHighGirth.Reserve
