module
public import RotaHighGirth.Pencil
public import RotaHighGirth.Spread

@[expose] public section
namespace RotaHighGirth
open Finset Matroid
open scoped Classical

variable {E : Type*} [DecidableEq E] {n : ℕ} {M : Matroid E}
variable {B : Fin n → Finset E} {G : Fin n → Fin n → E} {u : Fin n}

/-- Corollary 2.4 in a local neighborhood. The occurrence bound is in terms
of any n labels, which is convenient for Section 5. -/
theorem localFar (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (hn : 2 ≤ n) (cheap : Local M B G 20)
    (dep : M.Dep (cols G u)) {d : ℕ} (low : ∀ U : Finset E, U.card = n → d ≤ outside B U) :
    ∃ H j, Local M B H 16 ∧ intrusion G H ≤ 4 ∧ M.Dep (cols H j) ∧
      d ≤ 3 * (∑ v, away (cols H v) (M.closure (cols H j))) := by
  by_contra fail
  have few (H : Set E) (flat : BadFlat M B G H) : 3 * (∑ i, away (B i) H) < d := by
    obtain ⟨V,j,ok,dist,_,bad,rfl⟩ := flat
    rw [← awaySum ok.1 (fun i => baseSize rk (rows i))]
    exact lt_of_not_ge fun h => fail ⟨V,j,ok,dist,bad,h⟩
  apply noPencil _ rk rows hg hn cheap dep
  intro H K L h k l
  let U := univ.biUnion B
  let T := U.filter fun e => e ∈ H ∩ K ∩ L
  have sub : (T : Set E) ⊆ H ∩ K ∩ L := fun _ a => (mem_filter.mp a).2
  suffices n-2 ≤ T.card by
    obtain ⟨X,sx,hx⟩ := exists_subset_card_eq this
    have ss := (coe_subset.mpr sx).trans sub
    exact ⟨X,hx,smallIndep hg hn (fun _ a => h.lower (ss a).1.1) hx.le,ss⟩
  by_contra! bad
  have bu (i : Fin n) : B i ⊆ U := fun _ e => mem_biUnion.mpr ⟨i,mem_univ _,e⟩
  have large : n ≤ U.card := (baseSize rk (rows u)).symm.trans_le (card_le_card (bu u))
  obtain ⟨W,tw,_,size⟩ := exists_subsuperset_card_eq (show T ⊆ U from filter_subset _ _)
    (show T.card ≤ n by omega) large
  have row (i : Fin n) : (B i \ W).card ≤ away (B i) H + away (B i) K + away (B i) L := by
    refine le_trans ?_ ((awayUnion (A := B i) (H ∩ K) L).trans
      (Nat.add_le_add_right (awayUnion H K) _))
    apply card_le_card
    intro e he
    obtain ⟨ei,ew⟩ := mem_sdiff.mp he
    exact omits.mpr ⟨ei,fun h => ew (tw (mem_filter.mpr ⟨bu i ei,h⟩))⟩
  have sum := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_add_distrib,sum_add_distrib] at sum
  have := (low W size).trans sum
  have := few H h
  have := few K k
  have := few L l
  omega
end RotaHighGirth
