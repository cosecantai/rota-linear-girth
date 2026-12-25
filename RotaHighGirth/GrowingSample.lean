module

public import RotaHighGirth.GrowingRisks

@[expose] public section
namespace RotaHighGirth.Growing.Permission
open Finset RotaAllocation RotaRectangular
open scoped Classical
noncomputable section
variable {E I J : Type*} [DecidableEq E] [Fintype E] {n m : ℕ}
variable {Q : Fin n → Finset E} {A : Finset E}

variable {ρ : Finset E → ℕ}

/-- A precomputed family of possible witnesses for failed rank inequalities.
Its bound is independent of the sampled permissions. -/
def Catalogue (n : ℕ) (ρ : Finset E → ℕ) :=
  ∃ C : Finset (Fin n → Finset E),
    (∑ X ∈ C, Real.exp (-(12*Real.log n/n)*(↑(∑ j, (X j).card) : ℝ))) ≤
        Real.exp 8/(n:ℝ)^3 ∧
    ∀ P V, Violation ρ P V → (fun j => V \ cl ρ (V ∩ P j)) ∈ C

theorem risk_lt (large : 1000000 ≤ n) :
    Real.exp 8/(n:ℝ)^3 + n*Real.exp (-(n:ℝ)/200) < 1 := by
  have hn : (1000000:ℝ) ≤ n := by exact_mod_cast large
  have pos : 0 < (n:ℝ) := by linarith
  have a : Real.exp 8/(n:ℝ)^3 < 1/2 := by
    apply (div_lt_iff₀ (by positivity)).mpr
    have h : Real.exp 8 ≤ 3^8 := by
      rw [show (8:ℝ) = ↑(8:ℕ) * (1:ℝ) by norm_num, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le _
    linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1000000) hn 3]
  have b : (n:ℝ)*Real.exp (-(n:ℝ)/200) < 1/2 := by
    rw [neg_div,Real.exp_neg,← div_eq_mul_inv]
    apply (div_lt_iff₀ (Real.exp_pos _)).mpr
    have b := pow_le_pow_left₀ (by positivity : 0 ≤ (n:ℝ)/400+1)
      (Real.add_one_le_exp ((n:ℝ)/400)) 2
    rw [← Real.exp_nat_mul,show (↑(2:ℕ):ℝ)*(n/400) = n/200 by norm_num; ring] at b
    nlinarith
  linarith

theorem chooseColumnMasks (large : 1000000 ≤ n) (hm : 0 < m) (book : Catalogue n ρ)
    (r : E → Fin n) (b : E → Fin m) (inj : Set.InjOn (fun e => (r e,b e)) A)
    (scale : 12*Real.log n/n ≤ 1/(m:ℝ)) (small : ∀ i, 400*(tags r b A i).card ≤ m) :
    ∃ P : Fin n → Finset E, (∀ U : Finset E, U.card ≤ ∑ j, ρ (U ∩ P j)) ∧
      ∀ j, Set.InjOn r ↑(P j ∩ A) ∧ (P j ∩ A).card ≤ n/100 := by
  obtain ⟨C,bound,listed⟩ := book
  let : NeZero m := ⟨hm.ne'⟩
  let fine (s : Fin n → Fin m) := Real.exp ((hits r b A s).card - (n:ℝ)/100)
  let price (p : Fin n → Fin n → Fin m) :=
    (∑ X ∈ C, miss r b A X p) + ∑ j, fine (p j)
  have cheap : mean price < 1 := by
    apply lt_of_le_of_lt _ (risk_lt large)
    have split : mean price =
        mean (fun p => ∑ X ∈ C, miss r b A X p) +
        mean (fun p : Fin n → Fin n → Fin m => ∑ j, fine (p j)) := by
      unfold mean price
      rw [sum_add_distrib,add_div]
    rw [split, mean_sum C (fun p X => miss r b A X p),
      mean_sum univ (fun (p : Fin n → Fin n → Fin m) j => fine (p j))]
    apply add_le_add
    · exact (sum_le_sum fun X _ => missBound r b hm inj scale X).trans bound
    calc
      _ = ∑ _j : Fin n, mean fine := sum_congr rfl (fun j _ => mean_eval j fine)
      _ ≤ ∑ _j : Fin n, Real.exp (-(n:ℝ)/200) := sum_le_sum fun j _ => loadBound r b hm small
      _ = _ := by simp
  obtain ⟨p,hp⟩ : ∃ p, price p < 1 := by
    by_contra! no
    exact cheap.not_ge ((mean_const 1).symm.trans_le (mean_mono no))
  unfold price at hp
  have nn (X : Fin n → Finset E) (_ : X ∈ C) : 0 ≤ miss r b A X p :=
    prod_nonneg fun j _ => by split <;> norm_num
  have pos (j : Fin n) (_ : j ∈ (univ : Finset (Fin n))) : 0 ≤ fine (p j) :=
    (Real.exp_pos _).le
  let P := fun j => permit r b A (p j)
  refine ⟨P,?_,?_⟩
  · intro U
    by_contra! bad
    obtain ⟨V,_,hv⟩ := existsViolation (ρ := ρ) (P := P) bad
    let X (j : Fin n) := V \ cl ρ (V ∩ P j)
    have dis (j : Fin n) : Disjoint (X j) (permit r b A (p j)) := by
      apply disjoint_left.mpr
      intro e he hm
      obtain ⟨v,out⟩ := mem_sdiff.mp he
      exact out (cl_contains ρ (V ∩ P j) (mem_inter.mpr ⟨v,hm⟩))
    have key : miss r b A X p = 1 := by simp [miss,dis]
    have le := single_le_sum nn (show X ∈ C from listed P V hv)
    linarith [sum_nonneg pos]
  intro j
  obtain ⟨one,cnt⟩ := permit_rows r b inj (p j)
  refine ⟨one,?_⟩
  unfold P
  rw [cnt]
  have le : fine (p j) < 1 := by
    have := single_le_sum pos (mem_univ j)
    linarith [sum_nonneg nn]
  have lt := Real.exp_lt_one_iff.mp le
  have h : 100*(hits r b A (p j)).card < n := by
    exact_mod_cast (show (100:ℝ) * (hits r b A (p j)).card < n by linarith)
  omega

end
end RotaHighGirth.Growing.Permission
