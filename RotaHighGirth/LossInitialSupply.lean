module
public import RotaHighGirth.LossCode

/-! Simultaneous initial supply and clearance by one family of row permutations. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

open Real
variable {D : Fin n → Finset E} {a : ℝ} {m b s : ℕ}
  {J Y Ω : Type*} [Fintype J] [Fintype Y] [Fintype Ω] [Nonempty Ω]

omit [DecidableEq E] in
theorem joint (f : J → Ω → Prop) (g : Y → Ω → Prop) (u v : ℝ)
    (hf : ∀ j, (∑ ω, if f j ω then (0:ℝ) else 1) ≤ Fintype.card Ω*u)
    (hg : ∀ y, (∑ ω, if g y ω then (0:ℝ) else 1) ≤ Fintype.card Ω*v)
    (risk : (Fintype.card J:ℝ)*u + Fintype.card Y*v < 1) :
    ∃ ω, (∀ j, f j ω) ∧ (∀ y, g y ω) := by
  by_contra bad
  let A (ω : Ω) (j : J) := if f j ω then (0:ℝ) else 1
  let B (ω : Ω) (y : Y) := if g y ω then (0:ℝ) else 1
  have one (ω : Ω) : 1 ≤ (∑ j, A ω j) + ∑ y, B ω y := by
    have left (j : J) (_ : j ∈ (univ : Finset J)) : 0 ≤ A ω j := by unfold A; split <;> norm_num
    have right (y : Y) (_ : y ∈ (univ : Finset Y)) : 0 ≤ B ω y := by unfold B; split <;> norm_num
    by_cases no : ∀ j, f j ω
    · have h : ¬ ∀ y, g y ω := fun h => bad ⟨ω,no,h⟩
      push Not at h
      obtain ⟨y,hy⟩ := h
      exact le_add_of_nonneg_of_le (sum_nonneg left)
        ((by simp [B,hy] : 1 ≤ B ω y).trans (single_le_sum right (mem_univ _)))
    push Not at no
    obtain ⟨j,hj⟩ := no
    exact le_add_of_le_of_nonneg ((by simp [A,hj] : 1 ≤ A ω j).trans
      (single_le_sum left (mem_univ _))) (sum_nonneg right)
  have pos : (0:ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  apply lt_irrefl (Fintype.card Ω : ℝ)
  calc
    _ = ∑ _ω : Ω, (1:ℝ) := by simp
    _ ≤ ∑ ω, ((∑ j, A ω j) + ∑ y, B ω y) := sum_le_sum fun ω _ => one ω
    _ = (∑ j, ∑ ω, A ω j) + ∑ y, ∑ ω, B ω y := by rw [sum_add_distrib]; exact congrArg₂ _ sum_comm sum_comm
    _ ≤ (∑ _j : J, Fintype.card Ω*u) + ∑ _y : Y, Fintype.card Ω*v :=
      add_le_add (sum_le_sum fun j _ => hf j) (sum_le_sum fun y _ => hg y)
    _ = Fintype.card Ω * (Fintype.card J*u + Fintype.card Y*v) := by
      simp only [sum_const,card_univ,nsmul_eq_mul]; ring
    _ < _ := mul_lt_of_lt_one_right pos risk

def Supplied (S : Finset (Fin n × E)) (K : Set E) (a : ℝ) (b : ℕ) (σ : Actions D) :=
  (∀ i : Fin n, 3*b ≤ (S.filter fun p => p.1 = i).card) → Cover D K a →
    100000*a*b ≤ ((omitted K σ S).card:ℝ)

theorem supplyBound (h : Params M D m k s a) (b : ℕ) (S : Finset (Fin n × E))
    (valid : Valid D S) (K : Set E) :
    (∑ σ : Actions D, if Supplied S K a b σ then (0:ℝ) else 1) ≤
      Fintype.card (Actions D)*exp (-35000*a*b) := by
  by_cases e : (∀ i : Fin n, 3*b ≤ (S.filter fun p => p.1 = i).card) ∧ Cover D K a
  · have le := supplyRare (D:=D) (K:=K) (by have := h.large; omega)
      (show 0 ≤ a from zero_le_one.trans h.scale)
      (fun i => (h.size i).2.trans h.width) valid e.1 e.2
    apply le_trans _ le
    apply sum_le_sum
    intro σ _
    simp only [Supplied,e.1,e.2,forall_const]
    split
    · split <;> norm_num
    next h => simp [lt_of_not_ge h]
  have ok (σ : Actions D) : Supplied S K a b σ := fun x y => (e ⟨x,y⟩).elim
  simp only [ok,↓reduceIte,sum_const_zero]
  positivity

abbrev Codes (D : Fin n → Finset E) :=
  Finset (Fin n) × (Fin n → Option (univ.biUnion D))

theorem codeBound (h : Params M D m k s a) :
    (Fintype.card (Codes D) : ℝ) ≤ 2^n*((n:ℝ)*n+1)^n := by
  have ub : (univ.biUnion D).card ≤ n*n := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s:=univ) (fun i _ => (h.size i).2.trans h.width)
  simp only [Codes,Fintype.card_prod,Fintype.card_finset,Fintype.card_fin,
    Fintype.card_fun,Fintype.card_option,Fintype.card_coe,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  have le : ((univ.biUnion D).card:ℝ) ≤ n*n := by exact_mod_cast ub
  gcongr

/-- Every supplied test and every group and flat are handled by a
single choice, even for matroids with infinite ambient ground set. -/
theorem initialSupply (h : Params M D m k s a) (tests : J → Test M D m k a)
    (groups : Finset (Fin n) → Finset (Fin n × E))
    (valid : ∀ q, Valid D (groups q))
    (risk : (Fintype.card J:ℝ)*((n:ℝ)^2*exp (-900*a)) +
      (2^n*((n:ℝ)*n+1)^n)*exp (-35000*a*b) < 1) :
    ∃ σ : Actions D, (∀ j, (tests j).Clear s σ) ∧
      ∀ q K, M.closure K = K → Supplied (groups q) K a b σ := by
  let g (c : Codes D) (σ : Actions D) := Supplied (groups c.1) (decode M c.2) a b σ
  obtain ⟨σ,clear,all⟩ := joint (fun j => (tests j).Clear s) g
    ((n:ℝ)^2*exp (-900*a)) (exp (-35000*a*b))
    (fun j => (tests j).rare h) (fun c => supplyBound h b _ (valid c.1) (decode M c.2))
    ((add_le_add le_rfl (mul_le_mul_of_nonneg_right (codeBound h) (exp_pos _).le)).trans_lt risk)
  refine ⟨σ,clear,?_⟩
  intro q K cl slots enough
  obtain ⟨f,eq⟩ := encode h.rank cl (univ.biUnion D)
  obtain ⟨same,count⟩ := traceEq eq σ _ (valid q) a
  rw [← count]
  exact all (q,f) slots (same.mpr enough)

end RotaHighGirth.Growing.Loss
