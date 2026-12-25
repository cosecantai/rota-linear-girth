module
public import RotaHighGirth.FSearchCompare

/-! Rebalance while preserving all exceptional entries. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked
variable {m r k : ℕ} {μ : Finset (Occ m r) → ℕ} {P Q G : Board m r}
  {M R : Finset (Occ m r)} {b j : Fin m} {x : Occ m r}
  {L : Finset (Fin m)} {f : Occ m r → Fin m}

theorem balance {Z : Board m r} (locked : Bolted Z M) (holds : Holds Z P)
     (law : RowRank m r μ) (fit : Fit M μ P) (all : used P = univ)
    (total : M.card ≤ m*k) (pos : 1 ≤ k) :
    ∃ Q, Fit M μ Q ∧ Holds Z Q ∧ used Q = univ ∧ ∀ j, count M (Q j) ≤ 2*k-1 := by
  classical
  let S := univ.filter (fun Q : Board m r => Fit M μ Q ∧ Holds Z Q ∧ used Q = univ)
  let g (Q : Board m r) (i : Fin m) := min (count M (Q i)) (2*k-1)
  obtain ⟨Q,mem,best⟩ := exists_max_image S (fun Q => ∑ i, g Q i)
    ⟨P,mem_filter.mpr ⟨mem_univ _,fit,holds,all⟩⟩
  obtain ⟨h,hz,cov⟩ := (mem_filter.mp mem).2
  refine ⟨Q,h,hz,cov,?_⟩
  intro b
  by_contra! heavy
  have ex : ∃ j, count M (Q j) < k := by
    by_contra! bad
    have more := sum_lt_sum (s:=univ) (f:=fun _ : Fin m => k) (g:=fun i => count M (Q i))
      (fun i _ => bad i) ⟨b,mem_univ _,by omega⟩
    have lim := h.total.trans total
    simp at more
    omega
  obtain ⟨j,light⟩ := ex
  have ne : b ≠ j := by rintro rfl; omega
  have sz := h.full law cov
  have rk (i : Fin m) := (h.ind i).trans (sz i)
  obtain ⟨X,Y,u⟩ := trade (Z:=∅) (H:=∅) (R:=univ) law (h.separate b) (h.dis ne)
    (by simp [count]; unfold count at heavy light; omega)
    (by simpa using sz b) (by simpa using rk b) (sz j) (rk j) (by simp) (by simp)
  obtain ⟨h',used',_⟩ := h.move law ne u (by simp) (by simpa using sz b) (sz j)
  let V := move Q b j X Y
  have hv : Holds Z V := by
    intro i x hx
    have z := hz i hx
    have a : x ∉ X := fun hi => locked.blocked hz (u.safe x hi).2 (mem_used.mpr ⟨i,hx⟩)
    have d : x ∉ Y := fun hi => (u.spent x hi).2.1 (locked.1 i hx)
    unfold V move
    split_ifs with e f
    · subst i; exact mem_union_left _ (mem_sdiff.mpr ⟨z,a⟩)
    · subst i; exact mem_union_left _ (mem_sdiff.mpr ⟨z,d⟩)
    exact z
  have worse := best V (mem_filter.mpr ⟨mem_univ _,h',hv,used'.trans cov⟩)
  have a : count M (V b) + X.card = count M (Q b) := by simpa [V,move] using u.leftCount
  have d : count M (V j) = count M (Q j) + X.card := by
    simpa [V,move,ne.symm] using u.rightCount (h.dis ne)
  have gain : g Q b + g Q j < g V b + g V j := by
    unfold g
    have := u.pos
    have := u.cap
    omega
  let T := (univ : Finset (Fin m)).erase b
  have sum (W : Board m r) : ∑ i, g W i = (∑ i ∈ T.erase j, g W i) + g W j + g W b := by
    rw [sum_erase_add _ _ (show j ∈ T by simp [T,ne.symm]),sum_erase_add _ _ (mem_univ _)]
  have eq : ∑ i ∈ T.erase j, g Q i = ∑ i ∈ T.erase j, g V i := by
    apply sum_congr rfl
    intro i hi
    obtain ⟨ij,it⟩ := mem_erase.mp hi
    have ib := (mem_erase.mp it).1
    simp [g,V,move,ib,ij]
  change ∑ i, g V i ≤ ∑ i, g Q i at worse
  rw [sum V,sum Q,eq] at worse
  omega


end RotaHighGirth.Fixed
