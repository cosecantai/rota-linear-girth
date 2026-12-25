module
public import RotaHighGirth.GrowingLightReserve

/-! Select one set of light labels whose intersection with every row
lies in a given interval. A fourth moment potential allows rounding
one label at a time. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset
open scoped Classical
variable {E : Type*} [DecidableEq E] {n h b : ℕ}

def energy (r x : ℝ) := (x^2 + 16*r)^2
def price (r x : ℝ) := 4*x*(x^2+16*r)

theorem energy_step {r d : ℝ} (x : ℝ) (hr : 0 ≤ r) (hd : |d| ≤ 1) :
    energy r (x+d) ≤ energy (r+1) x + price r x*d := by
  have dd : d^2 ≤ 1 := by nlinarith [(abs_le.mp hd).1,(abs_le.mp hd).2]
  have h : (x+d)^2+16*r ≤ x^2+16*r+2*x*d+1 := by linarith
  apply le_trans (pow_le_pow_left₀ (by positivity) h 2)
  unfold energy price
  nlinarith only [hr, mul_le_mul_of_nonneg_left dd (sq_nonneg x),sq_nonneg (x-d),dd,sq_nonneg x]

theorem rounding (B : Fin n → Finset E) (D : Finset E) (x : Fin n → ℝ)
    {p : ℝ} (pp : 0 ≤ p) (unit : p ≤ 1) :
    ∃ Y ⊆ D, ∑ i, (x i + ((B i ∩ Y).card:ℝ) - p*(B i ∩ D).card)^4 ≤
      ∑ i, energy (B i ∩ D).card (x i) := by
  induction D using Finset.induction_on generalizing x with
  | empty =>
    refine ⟨∅,Subset.rfl,le_of_eq (sum_congr rfl ?_)⟩
    intro i _
    simp [energy]; ring
  | @insert e D he ih =>
    let g (i) := if e ∈ B i then price (B i ∩ D).card (x i) else 0
    obtain ⟨a,bin,pay⟩ : ∃ a : ℝ, (a=0 ∨ a=1) ∧ (∑ i, g i)*(a-p) ≤ 0 := by
      rcases le_total (∑ i, g i) 0 with h|h
      · exact ⟨1,.inr rfl,mul_nonpos_of_nonpos_of_nonneg h (by linarith)⟩
      exact ⟨0,.inl rfl,mul_nonpos_of_nonneg_of_nonpos h (by linarith)⟩
    let y (i) := if e ∈ B i then x i + (a-p) else x i
    have card (i) (X : Finset E) (hx : e ∉ X) (hi : e ∈ B i) :
        (B i ∩ insert e X).card = (B i ∩ X).card + 1 := by
      rw [show B i ∩ insert e X = insert e (B i ∩ X) by ext z; by_cases hz : z=e <;> simp [hz,hi]]
      simp [hx]
    have miss (i) (X : Finset E) (hi : e ∉ B i) : B i ∩ insert e X = B i ∩ X := by
      ext z; by_cases hz : z=e <;> simp [hz,hi]
    have step (i) : energy (B i ∩ D).card (y i) ≤
        energy (B i ∩ insert e D).card (x i) + g i * (a-p) := by
      by_cases hi : e ∈ B i
      · simp only [y,g,hi,↓reduceIte,card i D he hi,Nat.cast_add,Nat.cast_one]
        exact energy_step _ (by positivity) (abs_le.mpr (by
          rcases bin with h|h <;> constructor <;> linarith))
      simp [y,g,hi,miss i D hi]
    obtain ⟨Y,sub,good⟩ := ih y
    let Z := if a=1 then insert e Y else Y
    refine ⟨Z,by unfold Z; split; exact insert_subset_insert _ sub; exact sub.trans (subset_insert ..),?_⟩
    have eq (i) : x i + ((B i ∩ Z).card:ℝ) - p*(B i ∩ insert e D).card =
        y i + ((B i ∩ Y).card:ℝ) - p*(B i ∩ D).card := by
      by_cases hi : e ∈ B i
      · have hy : e ∉ Y := fun h => he (sub h)
        rcases bin with h|h <;> simp [Z,y,h,hi,he,hy] <;> ring
      unfold Z; split <;> simp [y,hi,miss i D hi,miss i Y hi]
    simp_rw [eq]
    apply good.trans
    apply (sum_le_sum (fun i _ => step i)).trans
    rw [sum_add_distrib,← sum_mul]
    exact add_le_of_nonpos_right pay


theorem select (B : Fin n → Finset E) (D : Finset E)
    (lo : ∀ i, 5*h ≤ (B i ∩ D).card) (hi : ∀ i, (B i ∩ D).card ≤ n)
    (hn : 0 < n) (hh : h ≤ n) (hb : 4*b*n ≤ h^2) (big : 256*n^3 < b^4) :
    ∃ Y ⊆ D, ∀ i, 3*b ≤ (B i ∩ Y).card ∧ (B i ∩ Y).card ≤ h := by
  have pos : (0:ℝ) < n := by exact_mod_cast hn
  have hle : (h:ℝ) ≤ n := by exact_mod_cast hh
  have ble : 4*(b:ℝ)*n ≤ (h:ℝ)^2 := by exact_mod_cast hb
  let p := (h:ℝ)/(4*n)
  have pn : 0 ≤ p := by unfold p; positivity
  have val : 4*p*n = h := by unfold p; field_simp
  have unit : p ≤ 1 := by unfold p; rw [div_le_iff₀ (by positivity)]; linarith
  obtain ⟨Y,sub,good⟩ := rounding B D (fun _ => 0) pn unit
  refine ⟨Y,sub,fun i => ?_⟩
  have tot : (∑ i, energy (B i ∩ D).card 0) ≤ 256*(n:ℝ)^3 := by
    calc
      _ ≤ ∑ _i : Fin n, (16*(n:ℝ))^2 := by
        apply sum_le_sum; intro j _
        simp only [energy, zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_add]
        exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.mul_le_mul_left 16 (hi j)) _
      _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring
  have one := single_le_sum (s:=univ) (f:=fun j => (0 + ((B j ∩ Y).card:ℝ) - p*(B j ∩ D).card)^4)
    (fun j _ => by positivity) (mem_univ i)
  let x := ((B i ∩ Y).card:ℝ) - p*(B i ∩ D).card
  have err : |x| < b := by
    apply lt_of_pow_lt_pow_left₀ 4 (Nat.cast_nonneg _)
    rw [Even.pow_abs (by decide : Even 4)]
    simp only [zero_add] at one good
    exact (one.trans (good.trans tot)).trans_lt (by exact_mod_cast big)
  have bl : b ≤ p*(h:ℝ) := by
    apply le_of_mul_le_mul_left _ pos
    nlinarith only [ble,congrArg (fun z : ℝ => h*z) val]
  have bu : 4*(b:ℝ) ≤ h := by
    apply le_of_mul_le_mul_right _ pos
    nlinarith
  have il : 5*(h:ℝ) ≤ (B i ∩ D).card := by exact_mod_cast lo i
  have iu : ((B i ∩ D).card:ℝ) ≤ n := by exact_mod_cast hi i
  obtain ⟨z,w⟩ := abs_lt.mp err
  unfold x at z w
  have low : 3*(b:ℝ) ≤ (B i ∩ Y).card := by nlinarith [mul_le_mul_of_nonneg_left il pn]
  have high : ((B i ∩ Y).card:ℝ) ≤ h := by nlinarith [mul_le_mul_of_nonneg_left iu pn]
  exact_mod_cast And.intro low high

end RotaHighGirth.Growing.ESpread
