module

public import RotaHighGirth.GrowingProject
public import RotaHighGirth.GrowingReservation

/-!
# Carrying a basis during pruning

An arbitrary loss of k candidates after pruning can consume all the choices for
a one-element deletion. Instead we extend the marked projection in the distant
row at each step. Only the fresh marks count against this step's budget.
-/

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k q : ℕ}
variable {H G Z W Y D D' B : Finset E}

/-- A projection basis increases by at most the number of deleted labels. -/
theorem projectionCost (rk : M.eRank = n) (gG : (G : Set E) ⊆ M.E)
    (sub : Z ⊆ G) (base : (M ／ (G : Set E)).IsBase D)
    (base' : (M ／ (↑(G \ Z) : Set E)).IsBase D') (inc : D ⊆ D') :
    (D' \ D).card ≤ Z.card := by
  have step := M.eRk_union_le_eRk_add_encard (↑(G \ Z) : Set E) Z
  rw [← coe_union, sdiff_union_of_subset sub, Set.encard_coe_eq_coe_finsetCard,
    ← rankCast, ← rankCast, ← ENat.natCast_add, ENat.natCast_le_natCast] at step
  have old := baseSize (projectionRank rk gG) base
  have new := baseSize (projectionRank rk ((coe_subset.mpr sdiff_subset).trans gG)) base'
  have eq := card_sdiff_add_card_eq_card inc
  omega

/-- Choose the set to contract together with a concrete projection basis in
the distant row. All replacement counts refer to its unmarked positions. -/
theorem markedProjection (rk : M.eRank = n) (hg : Girth M n k)
    (gH : (H : Set E) ⊆ M.E) (gW : (W : Set E) ⊆ M.E)
    (disj : Disjoint H W) (hq : 1 ≤ q) (many : 6*q*k < W.card)
    (large : n + 3*k + 6*q*k ≤ H.card + W.card)
    (row : M.IsBase (B : Set E)) (hy : (M ／ (H : Set E)).IsBase Y)
    (ys : Y ⊆ B) (free : Disjoint Y W) :
    ∃ G D : Finset E, G ⊆ H ∧ (H \ G).card ≤ k ∧
      (n : ℕ∞) ≤ M.eRk G + (((n - H.card) + 2*k : ℕ) : ℕ∞) ∧
      M.eRk H ≤ M.eRk G + k ∧
      (M ／ (G : Set E)).IsBase D ∧ D ⊆ B ∧ Y ⊆ D ∧
      ∀ (A : Set E), M.Spanning ((G : Set E) ∪ A) →
      ∀ Z : Finset E, Z ⊆ G → Z.Nonempty → Z.card ≤ 2*k →
        q * Z.card < (savingChoices M G Z A (W \ D)).card := by
  classical
  let eligible (G : Finset E) := ∃ V D : Finset E, WithinBudget M n k q H W G V ∧
    (M ／ (G : Set E)).IsBase D ∧ D ⊆ B ∧ Y ⊆ D ∧ Disjoint D V
  let search := H.powerset.filter eligible
  have start : H ∈ search := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl H), W, Y,
      ⟨Subset.refl H, Subset.refl W, by simp, by simp, ?_⟩,hy,ys,Subset.refl _,free⟩
    simpa [rk] using M.eRk_le_eRank ((H : Set E) ∪ W)
  obtain ⟨G, hG, minG⟩ := exists_min_image search card ⟨H, start⟩
  obtain ⟨V,D,state,base,ds,yd,clear⟩ := (mem_filter.mp hG).2
  have sub := state.sub
  have gG := (coe_subset.mpr sub).trans gH
  have bound := state.bound hg gH gW disj large
  refine ⟨G,D,sub,bound,?_,?_,base,ds,yd,?_⟩
  · have low := projectRankLower hg gG
    have size := card_sdiff_add_card_eq_card sub
    refine le_trans ?_ (add_le_add_left low _)
    rw [← ENat.natCast_add, ENat.natCast_le_natCast]
    omega
  · have h := M.eRk_union_le_eRk_add_encard (G : Set E) ↑(H \ G)
    rw [← coe_union, union_sdiff_of_subset sub, Set.encard_coe_eq_coe_finsetCard] at h
    exact h.trans (add_le_add_right (ENat.natCast_le_natCast.mpr bound) _)
  intro A span Z subZ nonempty small
  by_contra! few
  obtain ⟨D',base',ds',inc⟩ := extendProjection (G := G \ Z) row sdiff_subset base ds
  have loss : (V \ (W \ D')).card ≤ q * Z.card := by
    apply le_trans _ ((projectionCost rk gG subZ base base' inc).trans
      (Nat.le_mul_of_pos_left Z.card hq))
    apply card_le_card
    intro e he
    obtain ⟨hv,hn⟩ := mem_sdiff.mp he
    exact mem_sdiff.mpr ⟨by
      by_contra no
      exact hn (mem_sdiff.mpr ⟨state.pool hv,no⟩),disjoint_right.mp clear hv⟩
  have tooFew : (savingChoices M G Z A (W \ D')).card ≤ q * Z.card := by
    apply le_trans _ few
    apply card_le_card
    intro e he
    obtain ⟨mem,save⟩ := mem_savingChoices.mp he
    exact mem_savingChoices.mpr ⟨sdiff_subset_sdiff (Subset.refl _) inc mem,save⟩
  obtain ⟨V',rest,state'⟩ := state.prune bound gW many subZ small span loss tooFew
  have mem : G \ Z ∈ search := by
    refine mem_filter.mpr ⟨mem_powerset.mpr state'.sub, V',D',state',base',ds',yd.trans inc,?_⟩
    exact disjoint_right.mpr fun _ he => (mem_sdiff.mp (rest he)).2
  exact (card_lt_card (sdiff_ssubset subZ nonempty)).not_ge (minG _ mem)

end RotaHighGirth.Growing
