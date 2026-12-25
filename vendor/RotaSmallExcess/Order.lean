module
public import RotaSmallExcess.Grid
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] {n q k : ℕ}
variable {B : X → Z → Prop} {C : Y → Z → Prop}

def early (e : Z ≃ Fin (n+q)) (k : ℕ) (l : Z) : Prop := (e l).val < k

theorem num_early (e : Z ≃ Fin (n+q)) (hk : k ≤ n+q) : num (early e k) = k := by
  let f : {l // early e k l} ≃ Fin k :=
    ⟨fun l => ⟨(e l).val,l.property⟩, fun j => ⟨e.symm ⟨j.val,j.isLt.trans_le hk⟩,
      by simp [early]⟩, by intro l; simp, by intro j; simp⟩
  rw [← num_subtype, Fintype.card_congr f,Fintype.card_fin]

/-- A descending enumeration of the actual label deficits, padded by zeros. -/
theorem sortDeficits (nx : Fintype.card X = n) (nz : Fintype.card Z = n+q)
    (rows : ∀ i, num (B i) = n) :
    ∃ (e : Z ≃ Fin (n+q)) (d : ℕ → ℕ), Antitone d ∧
      (∑ i ∈ range (n+q), d i) = q*n ∧
      ∀ l, d (e l).val + num (fun i => B i l) = n := by
  let a := (Fintype.equivFinOfCardEq nz).symm
  let deficit (l : Z) := n - num (fun i => B i l)
  let f := (Tuple.sortDesc (deficit ∘ a)).trans a
  let d (k : ℕ) := if h : k < n+q then deficit (f ⟨k,h⟩) else 0
  have de (j : Fin (n+q)) : d j.val = deficit (f j) := by simp [d]
  have id (l : Z) : deficit l + num (fun i => B i l) = n :=
    Nat.sub_add_cancel ((num_bound _).trans_eq nx)
  refine ⟨f.symm,d,?_,?_,?_⟩
  · intro i j hij
    by_cases hj : j < n+q
    · have hi := hij.trans_lt hj
      simp only [d,hi,hj,dite_eq_left]
      exact Tuple.antitone_sortDesc (deficit ∘ a) (show (⟨i,hi⟩ : Fin (n+q)) ≤ ⟨j,hj⟩ from hij)
    · simp [d,hj]
  · rw [← Fin.sum_univ_eq_sum_range]
    simp only [de]
    rw [Equiv.sum_comp f deficit]
    have h := sum_congr (s₁ := univ) rfl (fun l _ => id l)
    rw [sum_add_distrib,← num_exchange B] at h
    simp only [rows,sum_const,card_univ,Nat.nsmul_eq_mul,nz,nx,add_mul] at h
    omega
  · intro l
    rw [de,f.apply_symm_apply,id]

theorem extendPrefix (nx : Fintype.card X = n) (hq : 50*q ≤ n) (hk : 25*k ≤ 4*n)
    (e : Z ≃ Fin (n+q)) (d : ℕ → ℕ) (mono : Antitone d)
    (total : ∑ i ∈ range (n+q), d i = q*n)
    (deficit : ∀ l, d (e l).val + num (fun i => B i l) = n)
    (freq : ∀ l, num (fun i => B i l) = num (fun j => C j l))
    (initial : ∃ T, Placed B C (early e (min k (n/16))) T) :
    ∃ T, Placed B C (early e k) T := by
  induction k with
  | zero => exact initial
  | succ k ih =>
    by_cases hk' : k+1 ≤ n/16
    · rwa [min_eq_left hk'] at initial
    rw [min_eq_right (by omega)] at initial
    obtain ⟨T,h⟩ := ih (by omega) (by rwa [min_eq_right (by omega)])
    let l := e.symm ⟨k, by omega⟩
    have el : (e l).val = k := by simp [l]
    have hd := tailDeficit d mono total (k := k) (by omega) (by omega)
    have hl := deficit l
    rw [el] at hl
    have large : 2 * num (early e k) ≤ num (fun i => B i l) := by
      rw [num_early e (by omega)]; omega
    obtain ⟨U,hU⟩ := h.extend l (by simp [early,el]) (freq l) large
    have he : early e (k+1) = fun z => early e k z ∨ z = l := by
      ext z
      have hz : z = l ↔ (e z).val = k := by
        rw [← el, Fin.val_inj,e.injective.eq_iff]
      rw [hz]
      unfold early
      omega
    rw [he]
    exact ⟨U,hU⟩
end RotaSmallExcess
