module

public import RotaHighGirth.SpreadColor

/-! Common omission blocks for all pairs of low-frequency labels. -/

@[expose] public section
namespace RotaHighGirth.Growing.Request
open Finset Real Reserve
variable {E : Type*} [DecidableEq E] {n h k q r : ℕ} {B : Fin n → Finset E}

/-- The energy argument from SpreadColor only needs these weaker bounds. -/
private theorem energyCap (hh : 2560000 ≤ h) (cube : n^2 ≤ h^3) (hk : 5*n ≤ k*h) (hk' : k ≤ n) :
    (n : ℝ) * (k * exp (2 / k * n)) ≤ exp (h / 2) := by
  by_cases hn : n = 0
  · simp [hn, (exp_pos _).le]
  have hpos : (0:ℝ) < h := Nat.cast_pos.mpr (by omega)
  have hk0 : (0:ℝ) < k := Nat.cast_pos.mpr (by
    by_contra! h'; rw [Nat.eq_zero_of_le_zero h',zero_mul] at hk; omega)
  have hbound : (2:ℝ) / k * n ≤ 2 * h / 5 := by
    have h₁ : 5 * (n:ℝ) ≤ k*h := by exact_mod_cast hk
    rw [div_mul_eq_mul_div,div_le_iff₀ hk0]
    linarith
  have hprod : (n:ℝ) * k ≤ (h : ℝ)^3 := by
    exact_mod_cast (Nat.mul_le_mul_left n hk').trans (by rw [← pow_two]; exact cube)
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

private theorem balanced (hh : 2560000 ≤ h) (cube : n^2 ≤ h^3) (pos : 0 < n) (size : ∀ i, (B i).card = n)
    (hk : 5*n ≤ k*h) (hk' : k ≤ n) :
    ∃ f : E → Fin k, ∀ i j, 2 * ((B i).filter fun e => f e = j).card ≤ h := by
  have hk0 : 0 < k := by by_contra! h';rw [Nat.eq_zero_of_le_zero h',zero_mul] at hk;omega
  let U := univ.biUnion B
  obtain ⟨f,hf⟩ := colorPotential B size U hk0
  refine ⟨f,fun i j => ?_⟩
  have lower (i : Fin n) (j : Fin k) : 0 ≤ energy (B i) U f j := (exp_pos _).le
  have a : energy (B i) U f j ≤ exp (h/2) :=
    (single_le_sum (fun l _ => lower i l) (mem_univ j)).trans
      ((single_le_sum (fun i _ => sum_nonneg (fun l _ => lower i l)) (mem_univ i)).trans
        (hf.trans (energyCap hh cube hk hk')))
  have hsub : B i ⊆ U := fun e he => mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  rw [energy,load,inter_eq_left.mpr hsub,sdiff_eq_empty_iff_subset.mpr hsub,
    card_empty,Nat.cast_zero,mul_zero,add_zero,exp_le_exp] at a
  rw [mul_comm]
  exact_mod_cast (le_div_iff₀ (show (0:ℝ) < 2 by norm_num)).mp a


theorem makeBlocks (hh : 2560000 ≤ h) (cube : n^2 ≤ h^3) (pos : 0 < n)
    (size : ∀ i, (B i).card = n) (hq : 5*n ≤ q*h) (small : q ≤ n)
    (cap : q*q*r ≤ n) :
    ∃ (S : Finset (Fin n)) (F : Fin n → Finset E), S.card = q*q*r ∧
      (∀ j i, (B i ∩ F j).card ≤ h) ∧ (∀ j x, x ∈ F j → freq B x+h ≤ n) ∧
      ∀ x y, freq B x+h ≤ n → freq B y+h ≤ n →
        r ≤ (S.filter fun j => (∀ i, x ∈ B i → x ∈ F j) ∧
          (∀ i, y ∈ B i → y ∈ F j)).card := by
  obtain ⟨f,hf⟩ := balanced hh cube pos size hq small
  have hp : 0 < q := by by_contra! h';rw [Nat.eq_zero_of_le_zero h',zero_mul] at hq;omega
  let z : Fin q := ⟨0,hp⟩
  obtain ⟨g⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ((Fin q × Fin q) × Fin r) ≤ Fintype.card (Fin n) by
      simp [Fintype.card_prod,cap])
  let a := Function.extend g Prod.fst (fun _ => (z,z))
  have ha (w : (Fin q × Fin q) × Fin r) : a (g w) = w.1 := by
    simp [a,Function.Injective.extend_apply g.injective]
  let S := univ.image g
  let U := univ.biUnion B
  let F := fun l => U.filter fun e =>
    freq B e + h ≤ n ∧ (f e = (a l).1 ∨ f e = (a l).2)
  refine ⟨S,F,?_,?_,fun l _ he => (mem_filter.mp he).2.1,?_⟩
  · simp [S,card_image_of_injective _ g.injective,Fintype.card_prod]
  · intro l i
    have hsub : B i ∩ F l ⊆ (B i).filter (fun e => f e = (a l).1) ∪
        (B i).filter (fun e => f e = (a l).2) := by
      intro e he
      obtain ⟨he,h⟩ := mem_inter.mp he
      rcases (mem_filter.mp h).2.2 with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨he,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨he,h⟩)
    refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
    have h1 := hf i (a l).1
    have h2 := hf i (a l).2
    omega
  intro x y hx hy
  have hu (i : Fin n) (e : E) (he : e ∈ B i) : e ∈ U :=
    mem_biUnion.mpr ⟨i,mem_univ _,he⟩
  let j (t : Fin r) := g ((f x,f y),t)
  have hinj : Function.Injective j := fun _ _ h => congrArg Prod.snd (g.injective h)
  have sub : univ.image j ⊆ S.filter fun l => (∀ i, x ∈ B i → x ∈ F l) ∧
      (∀ i, y ∈ B i → y ∈ F l) := by
    intro l hl
    obtain ⟨t,_,rfl⟩ := mem_image.mp hl
    refine mem_filter.mpr ⟨mem_image_of_mem g (mem_univ _),?_,?_⟩
    · exact fun i hi => mem_filter.mpr ⟨hu i x hi,hx,Or.inl (by simp [j,ha])⟩
    exact fun i hi => mem_filter.mpr ⟨hu i y hi,hy,Or.inr (by simp [j,ha])⟩
  simpa only [card_image_of_injective _ hinj,card_univ,Fintype.card_fin] using card_le_card sub

end RotaHighGirth.Growing.Request
