module
public import RotaHighGirth.LossPools

/-! A single interval of the clearance bound in Part G, equation (4). -/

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
theorem hits (ys : List E)
    (size : ∀ D ∈ Ds, D.card ≤ m) (valid : List.Forall₂ (fun x D => x ∈ D) ys Ds) :
    (Ds.length:ℝ) - errors K ys ≤ m*((Ds.length:ℝ)-omission Ds K) := by
  induction valid with
  | nil => simp [errors,omission]
  | @cons x D ys Ds hx _ ih =>
    have high := size D (by simp)
    have pos : (0:ℝ) < D.card := by exact_mod_cast card_pos.mpr (show D.Nonempty from ⟨x,hx⟩)
    have step := ih (fun A ha => size A (List.mem_cons_of_mem _ ha))
    have sub : misses D K ⊆ D := filter_subset _ _
    have le : (0:ℝ) ≤ 1 - (misses D K).card/(D.card:ℝ) := by
      rw [sub_nonneg,div_le_one pos]; exact_mod_cast card_le_card sub
    have b := mul_le_mul_of_nonneg_right (show (D.card:ℝ) ≤ m by exact_mod_cast high) le
    rw [mul_sub, mul_one,mul_div_cancel₀ _ pos.ne'] at b
    have eq : omission (D :: Ds) K = (misses D K).card/(D.card:ℝ) + omission Ds K := rfl
    rw [eq,List.length_cons,errors]
    split
    next h =>
      have ne : misses D K ≠ D := fun e => (mem_filter.mp (show x ∈ misses D K by rw [e]; exact hx)).2 h
      have lt : ((misses D K).card:ℝ) + 1 ≤ D.card := by
        exact_mod_cast Nat.succ_le_of_lt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩))
      push_cast
      linarith
    push_cast
    linarith [mul_nonneg (Nat.cast_nonneg m) le]

omit [DecidableEq E] in
theorem rowLower (hn : 0 < n) (big : 98*n ≤ 100*U.card) (take : 10*r ≤ 9*n)
    (ha : 0 ≤ a) (small : 10000*a ≤ n)
    (failure : ((misses U K).card : ℝ) ≤ 4*a) :
    mass (misses U K) (fun _ => 1) ≤
      (1-exp (-(60*a/n))) * (mass U (fun _ => 1) - r*1) := by
  have den : (8/100 : ℝ)*n ≤ (U.card:ℝ)-r := by
    have bound : 8*(n:ℝ)+100*r ≤ 100*U.card := by exact_mod_cast (by omega : 8*n+100*r ≤ 100*U.card)
    linarith
  have np : (0:ℝ) < n := by positivity
  let y := 60*a/n
  have ny : 0 ≤ y := by unfold y; positivity
  have lo : 0 ≤ 1 - exp (-y) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have h : 50*a/n ≤ 1 - exp (-y) := by
    rw [exp_neg,le_sub_comm,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have p : 0 ≤ 1-50*a/n := by rw [sub_nonneg,div_le_one np]; linarith
    apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp y) p)
    unfold y
    field_simp
    nlinarith [mul_nonneg ha (show 0 ≤ (n:ℝ)-300*a by linarith)]
  simp only [mass,sum_const,nsmul_eq_mul,mul_one]
  apply failure.trans
  exact le_trans (by field_simp; linarith : 4*a ≤ 50*a/n * ((8/100:ℝ)*n))
    (mul_le_mul h den (by positivity) lo)

omit [DecidableEq E] in
theorem exponent (hn : 0 < n) (ha : 0 ≤ a) (hx : 0 ≤ x) (small : 10000*a ≤ n)
    (room : 9000*a ≤ n*x) (cost : 500*((k:ℝ)+s) ≤ a)
    (take : 10*r ≤ 9*n) (rest : 100*l ≤ 11*n) :
    exp (-(9/10)*(n:ℝ)*x) ≤ exp (-(1/10)*(n:ℝ)*x) *
      (exp (-(60*a/n))^r * exp (-4*x)^l) * (exp (-(3+x))/2)^(k+s) := by
  have lo : exp (-(4+x)) ≤ exp (-(3+x))/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    have e := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) (exp_pos (-(4+x))).le
    rwa [← exp_add,show -(4+x)+1 = -(3+x) by ring] at e
  apply le_trans _ (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le lo (k+s)) (by positivity))
  rw [← exp_nat_mul,← exp_nat_mul,← exp_nat_mul,← exp_add,← exp_add,← exp_add,exp_le_exp]
  push_cast
  have r0 : (r:ℝ) ≤ n := by exact_mod_cast (by omega : r ≤ n)
  have r1 : (r:ℝ)*(60*a/n) ≤ 60*a :=
    (mul_le_mul_of_nonneg_right r0 (by positivity : 0 ≤ 60*a/n)).trans_eq
      (mul_div_cancel₀ _ (by positivity))
  have l1 : 100*(l:ℝ) ≤ 11*n := by exact_mod_cast rest
  have c : 100*((k:ℝ)+s) ≤ n := by linarith
  linarith [mul_le_mul_of_nonneg_right c hx,mul_le_mul_of_nonneg_right l1 hx]

def FailAt (M : Matroid E) (G : Set E) (U : Finset E) (Ds : List (Finset E))
    (s : ℕ) (a x : ℝ) (ys : List E) :=
  List.Forall₂ (fun e D => e ∈ D) ys Ds ∧
  ∃ K : Set E, M.closure K = K ∧ G ⊆ K ∧ errors K ys ≤ s ∧
    ((misses U K).card : ℝ) ≤ 4*a ∧
    (Ds.length:ℝ)*(1-exp (-x)) ≤ omission Ds K ∧
    omission Ds K ≤ (Ds.length:ℝ)*(1-exp (-2*x))

/-- Dyadic clearance estimate (4), counting independent draws from the
pools in the free rows other than the distinguished row. -/
theorem interval (rk : M.eRank = n)
    (loss : ∀ A ⊆ U ∪ combined Ds, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A)
    (hn : 100 ≤ n) (hm : 0 < m) (ha : 0 ≤ a) (hx : 0 ≤ x) (small : 10000*a ≤ n)
    (room : 9000*a ≤ n*x) (cost : 500*((k:ℝ)+s) ≤ a)
    (len : 99*n ≤ 100*Ds.length) (big : 98*n ≤ 100*U.card)
    (dis : Disjoint U (combined Ds)) (pair : Ds.Pairwise Disjoint)
    (size : ∀ D ∈ Ds, m ≤ 2*D.card ∧ D.card ≤ m) (G : Set E) :
    total Ds (fun ys => if FailAt M G U Ds s a x ys then 1 else 0) ≤
      volume Ds * exp (-(1/10)*(n:ℝ)*x) := by
  let r := 9*n/10
  let l := n-r
  have take : 10*r ≤ 9*n := by unfold r; omega
  have rest : 100*l ≤ 11*n := by unfold l r; omega
  have sz : r+l = n := by unfold l; omega
  have np : 0 < n := by omega
  have slack : 100*s ≤ n := by
    exact_mod_cast (show 100*(s:ℝ) ≤ n by linarith [Nat.cast_nonneg (α:=ℝ) k])
  have p (D) (h : D ∈ Ds) : D.Nonempty := card_pos.mp (by have := (size D h).1; omega)
  have first : Pool U (fun _ => 1) r 1 := by
    refine ⟨zero_le_one,fun _ _ => zero_le_one,fun _ _ => le_rfl,?_⟩
    simp [mass]
    omega
  have second := mixedPool hm pair (fun D h => (size D h).1) len np rest
  let b := FailAt M G U Ds s a x
  let d := volume Ds * exp (-(9/10)*(n:ℝ)*x)
  have estimate := twoStage rk loss first second dis sz
    (exp_pos (-(60*a/n))).le (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
    (exp_pos (-4*x)).le (exp_le_one_iff.mpr (by linarith))
    (exp_pos (-(3+x))) (exp_le_one_iff.mpr (by linarith)) d
    (mul_nonneg (volumeNonneg _) (exp_pos _).le) Ds p G s b
  have witnesses : ∀ ys, ys.length = Ds.length → b ys →
      ∃ K : Set E, M.closure K = K ∧ G ⊆ K ∧ errors K ys ≤ s ∧ denom (exp (-(3+x))) K Ds ≤ d ∧
        mass (misses U K) (fun _ => 1) ≤ (1-exp (-(60*a/n)))*(mass U (fun _ => 1) - r*1) ∧
        mass (misses (combined Ds) K) (mix Ds) ≤
          (1-exp (-4*x))*(mass (combined Ds) (mix Ds) - l*(2/m)) := by
    rintro ys _ ⟨valid,K,cl,inc,err,bad,many,few⟩
    have hit := hits (K:=K) ys (fun D h => (size D h).2) valid
    have e : (errors K ys:ℝ) ≤ s := by exact_mod_cast err
    exact ⟨K,cl,inc,err,productBound hx p (by exact_mod_cast len) many,
      rowLower np big take ha small bad,
      mixedLower hm s len rest slack p hx few (by linarith)⟩
  have upper := mul_le_mul_of_nonneg_left (exponent np ha hx small room cost take rest)
    (volumeNonneg Ds)
  rw [← mul_assoc,← mul_assoc] at upper
  exact le_of_mul_le_mul_right (le_of_mul_le_mul_right ((estimate witnesses).trans upper)
    (by positivity)) (by positivity)

end RotaHighGirth.Growing.Loss
