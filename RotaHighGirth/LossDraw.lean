module
public import RotaHighGirth.LossFrozen

/-! An adaptive clearance test. At a miss, split the weight evenly between
adjoining that element and skipping it. This sums over all bit strings at
once and retains one useful branch for each obstruction. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

variable {w : ℝ} {D : Finset E} {F K : Set E}

def norm (w : ℝ) (F : Set E) (D : Finset E) :=
  ∑ x ∈ D, if x ∈ F then (1:ℝ) else w

def total : List (Finset E) → (List E → ℝ) → ℝ
  | [], f => f []
  | D :: Ds, f => ∑ x ∈ D, total Ds (fun ys => f (x :: ys))

def price (M : Matroid E) (w : ℝ) : List (Finset E) → Set E → List E → ℝ
  | [], _, _ => 1
  | _ :: _, _, [] => 0
  | D :: Ds, F, x :: ys =>
    (if x ∈ F then price M w Ds F ys else
      (w/2) * (price M w Ds F ys + price M w Ds (M.closure (insert x F)) ys)) / norm w F D

omit [DecidableEq E] in
theorem normPos (hw : 0 < w) (h : D.Nonempty) (F : Set E) : 0 < norm w F D :=
  sum_pos (fun _ _ => by split <;> positivity) h

omit [DecidableEq E] in
theorem normMono (hw : w ≤ 1) (inc : F ⊆ K) (D : Finset E) : norm w F D ≤ norm w K D := by
  apply sum_le_sum
  intro x _
  by_cases h : x ∈ F
  · simp [h,inc h]
  simp only [h,↓reduceIte]
  split <;> simp_all

omit [DecidableEq E] in
theorem totalMix (Ds : List (Finset E)) (f g : List E → ℝ) (a b : ℝ) :
    total Ds (fun ys => a * (f ys + g ys) / b) =
      a * (total Ds f + total Ds g) / b := by
  induction Ds generalizing f g with
  | nil => rfl
  | cons D Ds ih =>
    simp only [total,ih]; simp only [← sum_div,mul_sum,sum_add_distrib,mul_add]

omit [DecidableEq E] in
theorem totalDiv (Ds : List (Finset E)) (f : List E → ℝ) (b : ℝ) :
    total Ds (fun ys => f ys / b) = total Ds f / b := by
  induction Ds generalizing f with
  | nil => rfl
  | cons D Ds ih => simp only [total,ih,sum_div]

omit [DecidableEq E] in
theorem priceNonneg (M : Matroid E) (hw : 0 < w) (Ds : List (Finset E)) (F : Set E)
    (ys : List E) : 0 ≤ price M w Ds F ys := by
  induction Ds generalizing F ys with
  | nil => simp [price]
  | cons D Ds ih =>
    cases ys with
    | nil => simp [price]
    | cons x ys =>
      rw [price]
      apply div_nonneg
      · split
        · exact ih _ _
        exact mul_nonneg (by positivity) (add_nonneg (ih _ _) (ih _ _))
      exact sum_nonneg fun _ _ => by split <;> positivity

omit [DecidableEq E] in
theorem priceMass (M : Matroid E) (hw : 0 < w) (Ds : List (Finset E))
    (pools : ∀ D ∈ Ds, D.Nonempty) (F : Set E) :
    total Ds (price M w Ds F) = 1 := by
  induction Ds generalizing F with
  | nil => rfl
  | cons D Ds ih =>
    have full := ih (fun A h => pools A (List.mem_cons_of_mem _ h))
    rw [total]
    calc
      _ = ∑ x ∈ D, (if x ∈ F then (1:ℝ) else w) / norm w F D := by
        apply sum_congr rfl
        intro x _
        by_cases h : x ∈ F
        · simp only [price,h,↓reduceIte,totalDiv,full]
        simp only [price,h,↓reduceIte,totalMix,full]
        ring
      _ = 1 := by rw [← sum_div]; exact div_self (normPos hw (pools D (by simp)) F).ne'

def errors (K : Set E) : List E → ℕ
  | [] => 0
  | x :: ys => if x ∈ K then errors K ys else errors K ys + 1

def denom (w : ℝ) (K : Set E) (Ds : List (Finset E)) := (Ds.map (norm w K)).prod

omit [DecidableEq E] in
theorem denomPos (hw : 0 < w) (K : Set E) (Ds : List (Finset E))
    (pools : ∀ D ∈ Ds, D.Nonempty) : 0 < denom w K Ds := by
  induction Ds with
  | nil => simp [denom]
  | cons D Ds ih =>
    exact mul_pos (normPos hw (pools D (by simp)) K)
      (ih (fun A h => pools A (List.mem_cons_of_mem _ h)))

omit [DecidableEq E] in
theorem priceLower (rk : M.eRank = n) (hw : 0 < w) (weak : w ≤ 1)
    (Ds : List (Finset E)) (pools : ∀ D ∈ Ds, D.Nonempty)
    (ys : List E) (len : ys.length = Ds.length)
    (closed : M.closure F = F) (cl : M.closure K = K) (inside : F ⊆ K)
    (b : ℕ) (budget : M.eRk F + ↑b = n) :
    (w/2)^(b + errors K ys) ≤ price M w Ds F ys * denom w K Ds := by
  induction Ds generalizing F ys b with
  | nil =>
    simp only [price,denom,List.map_nil,List.prod_nil,mul_one]
    exact pow_le_one₀ (by positivity) (by linarith)
  | cons D Ds ih =>
    cases ys with
    | nil => simp at len
    | cons x ys =>
      have tail := (show ∀ A ∈ Ds, A.Nonempty from fun A h => pools A (List.mem_cons_of_mem _ h))
      have go := fun {G} h i b e => ih tail ys (by simpa using len) (F:=G) h i b e
      let u := price M w Ds F ys
      let v := price M w Ds (M.closure (insert x F)) ys
      let c := if x ∈ F then u else (w/2)*(u+v)
      have nn : 0 ≤ u := priceNonneg M hw _ _ _
      have nn' : 0 ≤ v := priceNonneg M hw _ _ _
      have nonneg : 0 ≤ c := by unfold c; split <;> positivity
      have nD := normPos hw (pools D (by simp)) F
      have nT := denomPos hw K Ds tail
      change _ ≤ (c / norm w F D) * (norm w K D * denom w K Ds)
      have step : c * denom w K Ds ≤ (c / norm w F D) * (norm w K D * denom w K Ds) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right
          (by
            simpa [nD.ne'] using mul_le_mul_of_nonneg_left (normMono weak inside D) (div_nonneg nonneg nD.le)) nT.le
      apply le_trans _ step
      by_cases hit : x ∈ F
      · simp only [errors,inside hit,↓reduceIte,c,hit]
        exact go closed inside b budget
      have factor : c = (w/2)*(u+v) := by simp [c,hit]
      rw [factor,mul_assoc,errors]
      by_cases inK : x ∈ K
      · have ground : x ∈ M.E := M.closure_subset_ground _ (by rwa [cl])
        have up : M.eRk (M.closure (insert x F)) = M.eRk F + 1 := by
          rw [M.eRk_closure_eq,eRk_insert_eq_add_one (show x ∈ M.E \ M.closure F from
            ⟨ground,by rwa [closed]⟩)]
        have inc : M.closure (insert x F) ⊆ K :=
          (M.closure_subset_closure (Set.insert_subset inK inside)).trans cl.subset
        cases b with
        | zero =>
          have le := M.eRk_le_eRank (M.closure (insert x F))
          simp only [Nat.cast_zero,add_zero] at budget
          rw [up,budget,rk,← Nat.cast_succ,ENat.natCast_le_natCast] at le
          omega
        | succ b =>
          have e : M.eRk (M.closure (insert x F)) + ↑b = n := by
            rw [up,add_assoc,add_comm (1:ℕ∞),← Nat.cast_succ,budget]
          simp only [inK,↓reduceIte,Nat.succ_add,pow_succ']
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact (go (M.closure_closure _) inc b e).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left nn) nT.le)
      simp only [inK,↓reduceIte,← add_assoc,pow_succ']
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (go closed inside b budget).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right nn') nT.le)

omit [DecidableEq E] in
theorem totalCompare (Ds : List (Finset E)) (f g : List E → ℝ) (a b : ℝ)
    (h : ∀ ys, ys.length = Ds.length → f ys * a ≤ g ys * b) :
    total Ds f * a ≤ total Ds g * b := by
  induction Ds generalizing f g with
  | nil => exact h [] rfl
  | cons D Ds ih =>
    rw [total,total,sum_mul,sum_mul]
    exact sum_le_sum fun x _ => ih _ _ (fun ys len => h (x :: ys) (by simp [len]))

def Obstruction (M : Matroid E) (F : Set E) (Ds : List (Finset E)) (w d : ℝ)
    (s : ℕ) (ys : List E) : Prop :=
  ∃ K : Set E, M.closure K = K ∧ F ⊆ K ∧ errors K ys ≤ s ∧ denom w K Ds ≤ d

/- Count all obstructed draw sequences simultaneously. The obstruction
may depend on the entire sequence. There is no factor for the number of
flats, and the factor for branch choices is included in the left side. -/
omit [DecidableEq E] in
theorem obstructionBound (rk : M.eRank = n) (hw : 0 < w) (weak : w ≤ 1)
    (Ds : List (Finset E)) (pools : ∀ D ∈ Ds, D.Nonempty)
    (closed : M.closure F = F) (b s : ℕ) (budget : M.eRk F + ↑b = n)
    (d : ℝ) (hd : 0 ≤ d) :
    total Ds (fun ys => if Obstruction M F Ds w d s ys then 1 else 0) * (w/2)^(b+s) ≤ d := by
  let f := fun ys => if Obstruction M F Ds w d s ys then (1:ℝ) else 0
  suffices total Ds f * (w/2)^(b+s) ≤ total Ds (price M w Ds F) * d by
    simpa only [priceMass M hw Ds pools F,one_mul] using this
  apply totalCompare
  intro ys len
  have nn := priceNonneg M hw Ds F ys
  unfold f
  split
  next h =>
    obtain ⟨K,cl,inc,err,cap⟩ := h
    rw [one_mul]
    exact (pow_le_pow_of_le_one (by positivity : 0 ≤ w/2) (by linarith)
      (Nat.add_le_add_left err b)).trans
      ((priceLower rk hw weak Ds pools ys len closed cl inc b budget).trans
        (mul_le_mul_of_nonneg_left cap nn))
  rw [zero_mul]
  exact mul_nonneg nn hd

end RotaHighGirth.Growing.Loss
