module
public import RotaHighGirth.LossInterval

/-! Cover the possible omission fractions by at most n² intervals. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

open Real
variable {x a : ℝ} {K : Set E} {U : Finset E} {Ds : List (Finset E)} {m r l s : ℕ}

omit [DecidableEq E] in
theorem sumTotal {ι : Type*} (I : Finset ι) (Ds : List (Finset E))
    (f : ι → List E → ℝ) :
    total Ds (fun ys => ∑ i ∈ I, f i ys) = ∑ i ∈ I, total Ds (f i) := by
  induction Ds generalizing f with
  | nil => rfl
  | cons D Ds ih =>
    rw [total]
    simp only [total,ih (fun i ys => f i (_ :: ys))]
    rw [sum_comm]

omit [DecidableEq E] in
theorem chooseInterval (hn : 100 ≤ n) (ha : 1 ≤ a)
    (hm : m ≤ n) (len : 99*n ≤ 100*Ds.length) (upper : Ds.length ≤ n)
    (slack : 100*s ≤ n) (many : 9000*a ≤ omission Ds K)
    (hit : (Ds.length:ℝ)-s ≤ m*((Ds.length:ℝ)-omission Ds K)) :
    ∃ i ∈ range (n*n), (Ds.length:ℝ)*(1-exp (-(((i:ℝ)+1)*(9000*a/n)))) ≤ omission Ds K ∧
      omission Ds K ≤ (Ds.length:ℝ)*(1-exp (-2*(((i:ℝ)+1)*(9000*a/n)))) := by
  let z := 9000*a/n
  have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have zp : 0 < z := by unfold z; positivity
  have ne : 0 < n*n := Nat.mul_pos (by omega) (by omega)
  let threshold (j : ℕ) := (Ds.length:ℝ)*(1-exp (-((j:ℝ)*z)))
  let candidates := (range (n*n)).filter fun i => threshold (i+1) ≤ omission Ds K
  have start : 0 ∈ candidates := by
    refine mem_filter.mpr ⟨mem_range.mpr ne,le_trans ?_ many⟩
    unfold threshold
    norm_num
    calc
      _ ≤ (Ds.length:ℝ)*z := mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp (-z)]) (by positivity)
      _ ≤ (n:ℝ)*z := mul_le_mul_of_nonneg_right (by exact_mod_cast upper) zp.le
      _ = _ := mul_div_cancel₀ _ np.ne'
  have top : omission Ds K < threshold (n*n) := by
    let y := (↑(n*n):ℝ)*z
    have hy : 2*(n:ℝ) ≤ y := by
      unfold y z
      rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ np.ne']
      nlinarith
    have cap : (m:ℝ)*exp (-y) ≤ 1/2 := by
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
      linarith [add_one_le_exp y,show (m:ℝ) ≤ n by exact_mod_cast hm]
    by_contra! bad
    have short : (Ds.length:ℝ)-omission Ds K ≤ Ds.length*exp (-y) := by
      change (Ds.length:ℝ)*(1-exp (-y)) ≤ _ at bad
      linarith
    have sm : 2*(s:ℝ) < Ds.length := by exact_mod_cast (by omega : 2*s < Ds.length)
    linarith [mul_le_mul_of_nonneg_left short (Nat.cast_nonneg m),
      mul_le_mul_of_nonneg_left cap (Nat.cast_nonneg Ds.length)]
  obtain ⟨i,hi,hmax⟩ := exists_max_image candidates id ⟨0,start⟩
  obtain ⟨il,h⟩ := mem_filter.mp hi
  have next : omission Ds K < threshold ((i+1)+1) := by
    by_cases le : i+1 < n*n
    · by_contra! bad
      exact (Nat.lt_succ_self i).not_ge (hmax _ (mem_filter.mpr ⟨mem_range.mpr le,bad⟩))
    have e : i+1 = n*n := by have := mem_range.mp il; omega
    exact (show False by rw [e] at h; exact top.not_ge h).elim
  refine ⟨i,il,by simpa [threshold,z] using h,le_trans next.le ?_⟩
  unfold threshold z
  push_cast
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply sub_le_sub_left
  apply exp_le_exp.mpr
  change -2*((i+1:ℝ)*z) ≤ -((i+1+1:ℝ)*z)
  nlinarith [mul_nonneg (Nat.cast_nonneg i) zp.le]

theorem omissionsLower (_hm : 0 < m) (size : ∀ D ∈ Ds, D.card ≤ m) :
    ((misses (combined Ds) K).card:ℝ) ≤ m*omission Ds K := by
  induction Ds with
  | nil => simp [omission,combined,misses]
  | cons D Ds ih =>
    have eq : misses (combined (D :: Ds)) K = misses D K ∪ misses (combined Ds) K := by
      rw [combined,misses,filter_union]; rfl
    have b : ((misses D K).card:ℝ) ≤ m*(((misses D K).card:ℝ)/D.card) := by
      by_cases empty : D = ∅
      · simp [empty,misses]
      have dc : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr empty)
      rw [← mul_div_assoc,le_div_iff₀ dc,mul_comm (m:ℝ)]
      gcongr
      exact size D (by simp)
    rw [eq]
    have e : omission (D :: Ds) K = (misses D K).card/(D.card:ℝ) + omission Ds K := rfl
    rw [e,mul_add]
    exact le_trans (by exact_mod_cast card_union_le (misses D K) (misses (combined Ds) K))
      (add_le_add b (ih (fun A ha => size A (List.mem_cons_of_mem _ ha))))

def Failure (M : Matroid E) (G : Set E) (U : Finset E) (Ds : List (Finset E))
    (s : ℕ) (a : ℝ) (ys : List E) :=
  List.Forall₂ (fun e D => e ∈ D) ys Ds ∧ ∃ K : Set E,
    M.closure K = K ∧ G ⊆ K ∧ ¬ M.E ⊆ K ∧ errors K ys ≤ s ∧
    ((misses U K).card : ℝ) ≤ 4*a

/-- Clearance failure probability for a single distinguished row and a
single column. Pools are independent, and a proper flat must omit at
least 9000 a m occurrences across the other free rows. -/
theorem clearance (rk : M.eRank = n)
    (loss : ∀ A ⊆ U ∪ combined Ds, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A)
    (hn : 100 ≤ n) (hm : 0 < m) (mn : m ≤ n) (ha : 1 ≤ a)
    (small : 10000*a ≤ n) (cost : 500*((k:ℝ)+s) ≤ a)
    (len : 99*n ≤ 100*Ds.length) (upper : Ds.length ≤ n) (big : 98*n ≤ 100*U.card)
    (dis : Disjoint U (combined Ds)) (pair : Ds.Pairwise Disjoint)
    (size : ∀ D ∈ Ds, m ≤ 2*D.card ∧ D.card ≤ m) (G : Set E)
    (supply : ∀ K, M.closure K = K → G ⊆ K → ¬ M.E ⊆ K →
      9000*a*m ≤ ((misses (combined Ds) K).card : ℝ)) :
    total Ds (fun ys => if Failure M G U Ds s a ys then 1 else 0) ≤
      volume Ds * ((n:ℝ)^2 * exp (-900*a)) := by
  let z (i : ℕ) := ((i:ℝ)+1)*(9000*a/n)
  let f (i : ℕ) (ys : List E) := if FailAt M G U Ds s a (z i) ys then (1:ℝ) else 0
  let I := range (n*n)
  have nn (i) (ys) : 0 ≤ f i ys := by unfold f; split <;> simp
  have slack : 100*s ≤ n := by
    exact_mod_cast (show 100*(s:ℝ) ≤ n by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have union : total Ds (fun ys => if Failure M G U Ds s a ys then 1 else 0) ≤
      total Ds (fun ys => ∑ i ∈ I, f i ys) := by
    suffices h : ∀ ys, ys.length = Ds.length →
        (if Failure M G U Ds s a ys then (1:ℝ) else 0) * 1 ≤ (∑ i ∈ I, f i ys)*1 from
      by simpa using totalCompare Ds _ _ 1 1 h
    intro ys _
    rw [mul_one,mul_one]
    split
    next h =>
      obtain ⟨valid,K,cl,inc,pr,err,bad⟩ := h
      have hit := hits (K:=K) ys (fun D h => (size D h).2) valid
      have many : 9000*a ≤ omission Ds K := by
        apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m)
        rw [mul_comm (m:ℝ)]
        exact (supply K cl inc pr).trans (omissionsLower hm (fun D h => (size D h).2))
      obtain ⟨i,hi,lo,up⟩ := chooseInterval hn ha mn len upper slack many
        ((sub_le_sub_left (show (errors K ys:ℝ) ≤ s by exact_mod_cast err) _).trans hit)
      have good : FailAt M G U Ds s a (z i) ys := ⟨valid,K,cl,inc,err,bad,lo,up⟩
      exact le_trans (by simp [f,good]) (single_le_sum (fun i (_ : i ∈ I) => nn i ys) hi)
    exact sum_nonneg fun i _ => nn i ys
  rw [sumTotal] at union
  apply union.trans
  calc
    _ ≤ ∑ _i ∈ I, volume Ds * exp (-900*a) := by
      apply sum_le_sum
      intro i _
      have np : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have room : 9000*a ≤ n*z i := by
        unfold z
        rw [mul_left_comm,mul_div_cancel₀ _ np.ne']
        nlinarith [Nat.cast_nonneg (α:=ℝ) i]
      apply (interval rk loss hn hm (by linarith) (by unfold z; positivity)
        small room cost len big dis pair size G).trans
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (volumeNonneg Ds)
    _ = _ := by simp [I]; ring

end RotaHighGirth.Growing.Loss
