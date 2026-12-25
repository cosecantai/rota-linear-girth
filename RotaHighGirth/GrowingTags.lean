module

public import RotaHighGirth.GrowingMean

@[expose] public section
namespace RotaHighGirth.Growing.Permission
open Finset RotaAllocation RotaRectangular
open scoped Classical
noncomputable section
variable {E I J : Type*} [DecidableEq E] [Fintype E] {n m : ℕ}
variable {Q : Fin n → Finset E} {A : Finset E}

variable (r : E → Fin n) (b : E → Fin m)

def tags (X : Finset E) (i : Fin n) := (X.filter fun e => r e = i).image b

def permit (A : Finset E) (s : Fin n → Fin m) :=
  univ.filter fun e => e ∉ A ∨ s (r e) = b e

def hits (A : Finset E) (s : Fin n → Fin m) :=
  univ.filter fun i => s i ∈ tags r b A i

omit [DecidableEq E] [Fintype E] in
theorem tags_count (inj : Set.InjOn (fun e => (r e,b e)) A)
    {X : Finset E} (sub : X ⊆ A) : ∑ i, (tags r b X i).card = X.card := by
  have eq (i : Fin n) : (tags r b X i).card = (X.filter fun e => r e = i).card := by
    apply card_image_iff.mpr
    intro x hx y hy h
    obtain ⟨mx,rx⟩ := mem_filter.mp hx
    obtain ⟨my,ry⟩ := mem_filter.mp hy
    exact inj (sub mx) (sub my) (Prod.ext (rx.trans ry.symm) h)
  simp_rw [eq]
  rw [sum_card_fiberwise_eq_card_filter]
  simp

theorem permit_rows (inj : Set.InjOn (fun e => (r e,b e)) A) (s : Fin n → Fin m) :
    Set.InjOn r ↑(permit r b A s ∩ A) ∧ (permit r b A s ∩ A).card = (hits r b A s).card := by
  have pick (e : E) (he : e ∈ permit r b A s ∩ A) : s (r e) = b e :=
    ((mem_filter.mp (mem_inter.mp he).1).2).resolve_left (not_not.mpr (mem_inter.mp he).2)
  have one : Set.InjOn r ↑(permit r b A s ∩ A) := by
    intro x hx y hy same
    exact inj (mem_inter.mp hx).2 (mem_inter.mp hy).2
      (Prod.ext same ((pick x hx).symm.trans ((congrArg s same).trans (pick y hy))))
  refine ⟨one,?_⟩
  rw [← card_image_iff.mpr one]
  congr 1
  ext i
  simp only [mem_image,hits,mem_filter,mem_univ,true_and,tags]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨x,⟨(mem_inter.mp hx).2,rfl⟩,(pick x hx).symm⟩
  rintro ⟨x,⟨hx,rfl⟩,hb⟩
  exact ⟨x,mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,Or.inr hb.symm⟩,hx⟩,rfl⟩

theorem no_hit (hm : 0 < m) (inj : Set.InjOn (fun e => (r e,b e)) A)
    (X : Finset E) :
    mean (fun s => if Disjoint X (permit r b A s) then (1:ℝ) else 0) ≤
      Real.exp (-(X.card:ℝ)/m) := by
  have pos : 0 < (m:ℝ) := by exact_mod_cast hm
  by_cases sub : X ⊆ A
  · let f (i : Fin n) (x : Fin m) : ℝ := if x ∈ tags r b X i then 0 else 1
    have block (s : Fin n → Fin m) :
        (if Disjoint X (permit r b A s) then (1:ℝ) else 0) ≤ ∏ i, f i (s i) := by
      split
      next hd =>
        suffices ∀ i, f i (s i) = 1 by simp [this]
        intro i
        apply ite_eq_right
        intro h
        obtain ⟨x,hx,he⟩ := mem_image.mp h
        obtain ⟨mem,rx⟩ := mem_filter.mp hx
        exact disjoint_left.mp hd mem (mem_filter.mpr
          ⟨mem_univ _,Or.inr ((congrArg s rx).trans he.symm)⟩)
      exact prod_nonneg (fun i _ => by unfold f; split <;> norm_num)
    apply (mean_mono block).trans
    rw [mean_pi f, ← tags_count r b inj sub, Nat.cast_sum, ← sum_neg_distrib,
      div_eq_mul_inv,sum_mul,Real.exp_sum]
    apply prod_le_prod₀
    · intro i _
      unfold mean
      rw [Fintype.card_fin]
      exact div_nonneg (sum_nonneg fun _ _ => by unfold f; split <;> norm_num) pos.le
    intro i _
    unfold f
    rw [mean_if (tags r b X i) 0 1,Fintype.card_fin]
    apply le_trans _ (Real.add_one_le_exp _)
    rw [div_eq_mul_inv]
    have h : (m:ℝ) * (m:ℝ)⁻¹ = 1 := mul_inv_cancel₀ pos.ne'
    nlinarith
  have none (s : Fin n → Fin m) : ¬Disjoint X (permit r b A s) := by
    intro hd
    apply sub
    intro e he
    exact by_contra fun h => disjoint_left.mp hd he (mem_filter.mpr ⟨mem_univ _,Or.inl h⟩)
  simp [none,mean,(Real.exp_pos _).le]

end
end RotaHighGirth.Growing.Permission
