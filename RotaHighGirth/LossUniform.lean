module
public import RotaHighGirth.LossClearance

/-! Convert independent draw counts to the marginals of uniform row permutations. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

variable {I Ω : Type*} [Fintype Ω] {D : I → Finset E}

def Uniform (D : I → Finset E) (L : List I) (read : Ω → I → E) :=
  (∀ ω, ∀ i ∈ L, read ω i ∈ D i) ∧
    ∀ i ∈ L, ∀ x ∈ D i, ∀ y ∈ D i, ∃ e : Ω ≃ Ω,
      (∀ ω, read (e ω) i = y ↔ read ω i = x) ∧
      (∀ ω, ∀ j ≠ i, read (e ω) j = read ω j)

theorem splitSum (L : List I) (read : Ω → I → E) (i : I)
    (u : Uniform D (i :: L) read) (new : i ∉ L) (g : List E → ℝ) (x : E) (hx : x ∈ D i) :
    (∑ ω, if read ω i = x then g (L.map (read ω)) else 0) * (D i).card =
      ∑ ω, g (L.map (read ω)) := by
  classical
  let cost (y : E) := ∑ ω, if read ω i = y then g (L.map (read ω)) else 0
  have same (y) (hy : y ∈ D i) : cost x = cost y := by
    obtain ⟨e,atI,rest⟩ := u.2 i (by simp) x hx y hy
    unfold cost
    rw [← Equiv.sum_comp e (fun ω => if read ω i = y then g (L.map (read ω)) else 0)]
    apply sum_congr rfl
    intro ω _
    have eq : L.map (read (e ω)) = L.map (read ω) :=
      List.map_congr_left (fun j hj => rest ω j (by rintro rfl; contradiction))
    simp [eq,atI]
  calc
    _ = ∑ _y ∈ D i, cost x := by rw [sum_const,nsmul_eq_mul,mul_comm]
    _ = ∑ y ∈ D i, cost y := sum_congr rfl same
    _ = _ := by
      unfold cost
      rw [sum_comm]
      apply sum_congr rfl
      intro ω _
      simp [u.1 ω i (by simp)]

theorem sumMarginal (L : List I) (read : Ω → I → E)
    (u : Uniform D L read) (nodup : L.Nodup) (g : List E → ℝ) :
    (∑ ω, g (L.map (read ω))) * volume (L.map D) =
      Fintype.card Ω * total (L.map D) g := by
  classical
  induction L generalizing g with
  | nil => simp [total,volume]
  | cons i L ih =>
    obtain ⟨new,tail⟩ := List.nodup_cons.mp nodup
    have rest : Uniform D L read :=
      ⟨fun ω j h => u.1 ω j (List.mem_cons_of_mem _ h),
        fun j h => u.2 j (List.mem_cons_of_mem _ h)⟩
    have head : (∑ ω, g ((i::L).map (read ω))) =
        ∑ x ∈ D i, ∑ ω, if read ω i = x then g (x :: L.map (read ω)) else 0 := by
      rw [sum_comm]
      apply sum_congr rfl
      intro ω _
      simp [u.1 ω i (by simp)]
    rw [head,List.map_cons,total]
    change _ * ((D i).card * volume (L.map D)) = _
    rw [← mul_assoc,sum_mul,sum_mul,mul_sum]
    apply sum_congr rfl
    intro x hx
    rw [splitSum L read i u new (fun ys => g (x :: ys)) x hx]
    exact ih rest tail (fun ys => g (x :: ys))

abbrev Actions (D : I → Finset E) := ∀ i, Equiv.Perm (D i)

def permute (D : I → Finset E) (b : I → E) (σ : Actions D) (i : I) : E :=
  if h : b i ∈ D i then (σ i ⟨b i,h⟩).val else b i

theorem uniformPerm (D : I → Finset E) (L : List I) (b : I → E) (h : ∀ i ∈ L, b i ∈ D i) :
    Uniform D L (permute D b) := by
  classical
  refine ⟨fun σ i hi => ?_,?_⟩
  · rw [permute,dite_eq_left (h i hi)]
    exact Subtype.property _
  intro i hi x hx y hy
  let ρ : Actions D := Function.update 1 i (Equiv.swap (⟨x,hx⟩ : D i) ⟨y,hy⟩)
  refine ⟨Equiv.mulLeft ρ,fun σ => ?_,fun σ j ne => ?_⟩
  · have e : ρ i = Equiv.swap (⟨x,hx⟩ : D i) ⟨y,hy⟩ := by simp [ρ]
    rw [permute,permute,dite_eq_left (h i hi),dite_eq_left (h i hi)]
    change (ρ i (σ i ⟨b i,h i hi⟩)).val = y ↔ _
    have rel (a : D i) : (ρ i a).val = y ↔ a.val = x := by
      change (ρ i a).val = (⟨y,hy⟩ : D i).val ↔ a.val = (⟨x,hx⟩ : D i).val
      rw [← Subtype.ext_iff,← Subtype.ext_iff,e,← Equiv.eq_symm_apply]
      simp
    exact rel _
  have e : ρ j = 1 := by simp [ρ,ne]
  unfold permute
  split
  next hj =>
    change (ρ j (σ j ⟨b j,hj⟩)).val = _
    rw [e]; rfl
  rfl

end RotaHighGirth.Growing.Loss
