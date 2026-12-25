module
public import RotaHighGirth.LossSimultaneous

/-! A lower-tail estimate for sampling without replacement by swapping
two positions in the same row. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

open Real
variable {D : Fin n → Finset E} {K : Set E} {i : Fin n} {x y : E}
  {S : Finset (Fin n × E)}

def atCell (σ : Actions D) (p : Fin n × E) :=
  permute D (fun _ => p.2) σ p.1

def Valid (D : Fin n → Finset E) (S : Finset (Fin n × E)) :=
  ∀ p ∈ S, p.2 ∈ D p.1

def omitted (K : Set E) (σ : Actions D) (S : Finset (Fin n × E)) :=
  S.filter fun p => atCell σ p ∉ K

def fee (K : Set E) (σ : Actions D) (S : Finset (Fin n × E)) :=
  exp (-((omitted K σ S).card : ℝ))

def score (K : Set E) (σ : Actions D) (S : Finset (Fin n × E)) (p : Fin n × E) :=
  if atCell σ p ∈ K then 0 else fee K σ S

theorem atCellEq (σ : Actions D) (hx : x ∈ D i) :
    atCell σ (i,x) = (σ i ⟨x,hx⟩).val := by simp [atCell,permute,hx]

theorem swapAt (hx : x ∈ D i) (hy : y ∈ D i) :
    ∃ e : Actions D ≃ Actions D, (∀ σ, atCell (e σ) (i,x) = atCell σ (i,y)) ∧
      (∀ σ, atCell (e σ) (i,y) = atCell σ (i,x)) ∧
      (∀ σ p, p.2 ∈ D p.1 → p ≠ (i,x) → p ≠ (i,y) → atCell (e σ) p = atCell σ p) := by
  let ρ : Actions D := Function.update 1 i (Equiv.swap (⟨x,hx⟩ : D i) ⟨y,hy⟩)
  have eq : ρ i = Equiv.swap (⟨x,hx⟩ : D i) ⟨y,hy⟩ := by simp [ρ]
  refine ⟨Equiv.mulRight ρ,fun σ => ?_,fun σ => ?_,?_⟩
  · rw [atCellEq _ hx,atCellEq _ hy]
    change (σ i (ρ i ⟨x,hx⟩)).val = _
    simp [eq]
  · rw [atCellEq _ hy,atCellEq _ hx]
    change (σ i (ρ i ⟨y,hy⟩)).val = _
    simp [eq]
  rintro σ ⟨j,u⟩ hu nx ny
  rw [atCellEq _ hu,atCellEq _ hu]
  change (σ j (ρ j ⟨u,hu⟩)).val = _
  by_cases e : j = i
  · subst j
    have a : (⟨u,hu⟩ : D i) ≠ ⟨x,hx⟩ := fun h => nx (congrArg (Prod.mk i) (congrArg Subtype.val h))
    have b : (⟨u,hu⟩ : D i) ≠ ⟨y,hy⟩ := fun h => ny (congrArg (Prod.mk i) (congrArg Subtype.val h))
    rw [eq,Equiv.swap_apply_of_ne_of_ne a b]
  simp [ρ,e]

theorem scoreMax (K : Set E) (v : Valid D S) (hx : x ∈ D i) (hy : y ∈ D i)
    (new : (i,x) ∉ S) :
    ∑ σ : Actions D, score K σ S (i,y) ≤ ∑ σ : Actions D, score K σ S (i,x) := by
  obtain ⟨e,swap,_,rest⟩ := swapAt hx hy
  rw [← Equiv.sum_comp e (fun σ => score K σ S (i,x))]
  apply sum_le_sum
  intro σ _
  unfold score
  rw [swap]
  split
  · exact le_rfl
  next omittedY =>
    apply exp_le_exp.mpr
    apply neg_le_neg
    apply Nat.cast_le.mpr
    apply card_le_card
    intro p hp
    obtain ⟨inS,out⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨inS,?_⟩
    by_cases same : p = (i,y)
    · rwa [same]
    rwa [rest σ p (v p inS) (fun h => new (h ▸ inS)) same] at out

theorem scoreSum (K : Set E) (σ : Actions D) (S : Finset (Fin n × E)) (i : Fin n) :
    ∑ y ∈ D i, score K σ S (i,y) = (misses (D i) K).card * fee K σ S := by
  let g (x : D i) := if x.val ∈ K then (0:ℝ) else fee K σ S
  calc
    _ = ∑ x : D i, g (σ i x) := by
      rw [← sum_attach (D i)]
      exact sum_congr rfl fun x _ => by simp [score,atCellEq σ x.property,g]
    _ = ∑ x : D i, g x := Equiv.sum_comp _ _
    _ = ∑ y ∈ D i, if y ∉ K then fee K σ S else 0 := by
      rw [← sum_attach (D i) (fun y => if y ∉ K then fee K σ S else 0)]
      exact sum_congr rfl fun x _ => by simp [g]
    _ = _ := by rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

def meanAt (D : Fin n → Finset E) (K : Set E) (p : Fin n × E) : ℝ :=
  (misses (D p.1) K).card/(D p.1).card

def expected (D : Fin n → Finset E) (K : Set E) (S : Finset (Fin n × E)) : ℝ :=
  ∑ p ∈ S, meanAt D K p

theorem scoreLower (K : Set E) (v : Valid D S) (hx : x ∈ D i) (new : (i,x) ∉ S) :
    meanAt D K (i,x) * (∑ σ : Actions D, fee K σ S) ≤
      ∑ σ : Actions D, score K σ S (i,x) := by
  have hp : (0:ℝ) < (D i).card := by exact_mod_cast card_pos.mpr (show (D i).Nonempty from ⟨x,hx⟩)
  unfold meanAt
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hp).mpr
  calc
    _ = ∑ σ : Actions D, ∑ y ∈ D i, score K σ S (i,y) := by simp_rw [scoreSum,mul_sum]
    _ = ∑ y ∈ D i, ∑ σ : Actions D, score K σ S (i,y) := sum_comm
    _ ≤ ∑ _y ∈ D i, ∑ σ : Actions D, score K σ S (i,x) :=
      sum_le_sum fun y hy => scoreMax K v hx hy new
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem feeInsert (K : Set E) (σ : Actions D) (p : Fin n × E) (new : p ∉ S) :
    fee K σ (insert p S) = fee K σ S - (1-exp (-1))*score K σ S p := by
  by_cases h : atCell σ p ∈ K
  · simp [fee,score,omitted,filter_insert,h]
  have fresh : p ∉ omitted K σ S := fun hx => new (mem_filter.mp hx).1
  have eq : omitted K σ (insert p S) = insert p (omitted K σ S) := by
    simp [omitted,filter_insert,h]
  unfold score
  simp only [h,↓reduceIte,fee,eq,card_insert_of_notMem fresh,Nat.cast_add,Nat.cast_one,
    neg_add,exp_add]
  ring

/-- Exponential moment of the number of omissions, for any prescribed slots. -/
theorem moment (K : Set E) (v : Valid D S) :
    (∑ σ : Actions D, fee K σ S) ≤ Fintype.card (Actions D) * exp (-(1-exp (-1))*expected D K S) := by
  induction S using Finset.induction_on with
  | empty => simp [fee,omitted,expected]
  | @insert p S new ih =>
    obtain ⟨i,x⟩ := p
    have u : Valid D S := fun p h => v p (mem_insert_of_mem h)
    have g := v _ (mem_insert_self (i,x) S)
    let c := 1 - exp (-1)
    have nn : 0 ≤ c := sub_nonneg.mpr (exp_le_one_iff.mpr (by norm_num))
    have lower := mul_le_mul_of_nonneg_left (scoreLower K u g new) nn
    have pn : 0 ≤ ∑ σ : Actions D, fee K σ S := sum_nonneg fun _ _ => (exp_pos _).le
    have e : expected D K (insert (i,x) S) = meanAt D K (i,x) + expected D K S :=
      sum_insert new
    simp only [feeInsert _ _ _ new,sum_sub_distrib,← mul_sum]
    rw [e,mul_add,exp_add]
    calc
      _ ≤ (1 + -c * meanAt D K (i,x)) * (∑ σ : Actions D, fee K σ S) := by
        unfold c at *
        linarith
      _ ≤ exp (-c * meanAt D K (i,x)) * (∑ σ : Actions D, fee K σ S) :=
        mul_le_mul_of_nonneg_right (by rw [add_comm]; exact add_one_le_exp _) pn
      _ ≤ _ := by
        rw [mul_left_comm (↑(Fintype.card (Actions D)) : ℝ)]
        exact mul_le_mul_of_nonneg_left (ih u) (exp_pos _).le

variable {a : ℝ} {b : ℕ}

theorem expectedHigh (hn : 0 < n) (size : ∀ i, (D i).card ≤ n)
    (slots : ∀ i : Fin n, 3*b ≤ (S.filter fun p => p.1 = i).card)
    (supply : 90000*a*n ≤ ∑ i, ((misses (D i) K).card:ℝ)) :
    270000*a*b ≤ expected D K S := by
  have np : (0:ℝ) < n := by positivity
  have split : expected D K S =
      ∑ i, ((S.filter fun p => p.1 = i).card:ℝ) * ((misses (D i) K).card/(D i).card) := by
    calc
      _ = ∑ i, ∑ p ∈ S, if p.1 = i then ((misses (D i) K).card:ℝ)/(D i).card else 0 := by
        rw [sum_comm]
        simp [expected,meanAt]
      _ = _ := sum_congr rfl (fun i _ => by rw [← sum_filter,sum_const,nsmul_eq_mul])
  rw [split]
  calc
    _ = (3*(b:ℝ)/n) * (90000*a*n) := by field_simp; ring
    _ ≤ (3*(b:ℝ)/n) * ∑ i, ((misses (D i) K).card:ℝ) :=
      mul_le_mul_of_nonneg_left supply (by positivity)
    _ ≤ _ := by
      rw [mul_sum]
      apply sum_le_sum
      intro i _
      by_cases zero : D i = ∅
      · simp [zero,misses]
      have dc : (0:ℝ) < (D i).card := by
        exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr zero)
      rw [div_mul_eq_mul_div,← mul_div_assoc]
      gcongr
      exact_mod_cast slots i
      exact size i

/-- One group and flat in the initial supply estimate. -/
theorem supplyRare (hn : 0 < n) (ha : 0 ≤ a) (size : ∀ i, (D i).card ≤ n)
    (v : Valid D S) (slots : ∀ i : Fin n, 3*b ≤ (S.filter fun p => p.1 = i).card)
    (supply : 90000*a*n ≤ ∑ i, ((misses (D i) K).card:ℝ)) :
    (∑ σ : Actions D, if ((omitted K σ S).card:ℝ) < 100000*a*b then (1:ℝ) else 0) ≤
      Fintype.card (Actions D) * exp (-35000*a*b) := by
  have lo := expectedHigh hn size slots supply
  have ht : 1/2 ≤ 1-exp (-1) := by
    rw [le_sub_comm,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith [exp_one_gt_d9]
  have nn : 0 ≤ 270000*a*b := by positivity
  have h := mul_le_mul ht lo nn (by linarith)
  calc
    _ ≤ ∑ σ : Actions D, exp (100000*a*b)*fee K σ S := by
      apply sum_le_sum
      intro σ _
      unfold fee
      rw [← exp_add]
      split
      · apply one_le_exp_iff.mpr; linarith
      exact (exp_pos _).le
    _ ≤ exp (100000*a*b)*(Fintype.card (Actions D)*exp (-(1-exp (-1))*expected D K S)) := by
      rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (moment K v) (exp_pos _).le
    _ ≤ _ := by
      rw [mul_left_comm,← exp_add]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by positivity)

end RotaHighGirth.Growing.Loss
