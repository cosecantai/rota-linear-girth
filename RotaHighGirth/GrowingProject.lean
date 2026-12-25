module

public import RotaHighGirth.GrowingGeometry

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid
variable {E : Type*} {n k q : ℕ} {M : Matroid E}

/-- A lower bound on the rank of any finite set of labels. -/
theorem projectRankLower (hg : Girth M n k) {A : Finset E} (g : (A : Set E) ⊆ M.E) :
    ((min A.card (n - k) : ℕ) : ℕ∞) ≤ M.eRk A := by
  obtain ⟨I, sub, size⟩ := exists_subset_card_eq (min_le_left A.card (n-k))
  have hs := coe_subset.mpr sub
  have hi := smallIndep hg (hs.trans g) (size.trans_le (min_le_right _ _))
  simpa only [Set.encard_coe_eq_coe_finsetCard, size] using hi.encard_le_eRk_of_subset hs

variable [DecidableEq E]

/-- A candidate entry which permits at least one deletion in the test. -/
def SavesDeletion (M : Matroid E) (G Z : Finset E) (A : Set E) (w : E) : Prop :=
  ∃ x ∈ Z, M.Spanning (insert w ((G.erase x : Set E) ∪ A))

/-- The set of choices irrespective of collisions. In particular a collision
is counted only when it already gives a spanning set. -/
noncomputable def savingChoices (M : Matroid E) (G Z : Finset E) (A : Set E)
    (W : Finset E) : Finset E := by
  classical
  exact W.filter (SavesDeletion M G Z A)

@[simp] theorem mem_savingChoices {G Z W : Finset E} {A : Set E} {w : E} :
    w ∈ savingChoices M G Z A W ↔ w ∈ W ∧ SavesDeletion M G Z A w := by
  classical
  simp [savingChoices]

omit [DecidableEq E] in
/-- If adding a ground-set element fails to replace x in a spanning set,
the element lies in the closure of the remainder and x does not. -/
private theorem failedReplacement {x w : E} {T : Set E}
    (span : M.Spanning (insert x T)) (gw : w ∈ M.E)
    (fail : ¬ M.Spanning (insert w T)) :
    w ∈ M.closure T ∧ x ∉ M.closure T := by
  have ground : T ⊆ M.E := (Set.subset_insert _ _).trans span.subset_ground
  rw [spanning_iff_closure_eq (Set.insert_subset gw ground)] at fail
  constructor
  · by_contra hw
    exact fail ((closure_insert_congr (show w ∈ M.closure (insert x T) \ M.closure T from
      ⟨by rwa [span.closure_eq], hw⟩)).trans span.closure_eq)
  · intro hx
    have st : M.Spanning T := (spanning_iff_closure_eq ground).mpr
      ((closure_insert_eq_of_mem_closure hx).symm.trans span.closure_eq)
    exact fail (st.closure_eq_of_superset (Set.subset_insert _ _))

/-- Adding all elements of Z contributes their full rank if each is
outside the span of the others even over the given set B. -/
private theorem independentIncrements {Z : Finset E} {B : Set E}
    (hZ : ∀ x ∈ Z, x ∈ M.E \ M.closure ((Z.erase x : Set E) ∪ B)) :
    M.eRk ((Z : Set E) ∪ B) = M.eRk B + Z.card := by
  induction Z using Finset.induction_on with
  | empty => simp
  | @insert x Z hx ih =>
    have he := hZ x (mem_insert_self x Z)
    rw [erase_insert hx] at he
    rw [coe_insert, Set.insert_union, eRk_insert_eq_add_one he, ih, card_insert_of_notMem hx]
    · simp [add_assoc]
    · intro y hy
      refine ⟨(hZ y (mem_insert_of_mem hy)).1, fun bad =>
        (hZ y (mem_insert_of_mem hy)).2 (M.closure_subset_closure ?_ bad)⟩
      exact Set.union_subset_union_left _ (coe_subset.mpr (erase_subset_erase y (subset_insert _ _)))

/-- Simultaneously deleting Z and keeping only failed choices V decreases
rank by at least the number of deletions. -/
theorem pruningRankDrop {G Z V : Finset E} {A : Set E}
    (sub : Z ⊆ G) (span : M.Spanning ((G : Set E) ∪ A))
    (ground : (V : Set E) ⊆ M.E) (nv : V.Nonempty)
    (bad : ∀ w ∈ V, ¬ SavesDeletion M G Z A w) :
    M.eRk ((↑(G \ Z) : Set E) ∪ V) + Z.card ≤ M.eRk ((G : Set E) ∪ V) := by
  let B : Set E := (↑(G \ Z) : Set E) ∪ V
  have hZ (x : E) (hx : x ∈ Z) :
      x ∈ M.E \ M.closure ((Z.erase x : Set E) ∪ B) := by
    have xs : x ∈ G := sub hx
    let T : Set E := (G.erase x : Set E) ∪ A
    have hs : M.Spanning (insert x T) := by
      unfold T
      rw [← Set.insert_union, ← coe_insert, insert_erase xs]
      exact span
    have fail (w : E) (hw : w ∈ V) : w ∈ M.closure T ∧ x ∉ M.closure T :=
      failedReplacement hs (ground hw) (fun h => bad w hw ⟨x, hx, h⟩)
    obtain ⟨w,hw⟩ := nv
    refine ⟨span.subset_ground (Or.inl xs), fun hc => (fail w hw).2 ?_⟩
    apply M.closure_subset_closure_of_subset_closure _ hc
    intro y hy
    have gt : T ⊆ M.E := (Set.subset_insert _ _).trans hs.subset_ground
    rcases hy with h | h | h
    · exact M.mem_closure_of_mem (Or.inl (erase_subset_erase x sub h)) gt
    · obtain ⟨ym,yn⟩ := mem_sdiff.mp h
      exact M.mem_closure_of_mem (Or.inl (mem_erase.mpr ⟨by rintro rfl; exact yn hx, ym⟩)) gt
    exact (fail y h).1
  rw [← independentIncrements hZ]
  apply M.eRk_mono
  rintro y (hy | hy | hy)
  · exact Or.inl (sub hy)
  · exact Or.inl (mem_sdiff.mp hy).1
  exact Or.inr hy

/-- Each deletion is paid for by a rank decrease and at most 2q choices
lost from the exceptional row. V is the unused part of that row. -/
structure WithinBudget (M : Matroid E) (n k q : ℕ) (H W G V : Finset E) : Prop where
  sub : G ⊆ H
  pool : V ⊆ W
  steps : (H \ G).card ≤ 3 * k
  cost : W.card ≤ V.card + 2 * q * (H \ G).card
  drop : M.eRk ((G : Set E) ∪ V) + (H \ G).card ≤ n

variable {H W G V : Finset E}

/-- Girth bounds the number of paid deletions. -/
theorem WithinBudget.bound (state : WithinBudget M n k q H W G V)
    (hg : Girth M n k) (gH : (H : Set E) ⊆ M.E) (gW : (W : Set E) ⊆ M.E)
    (disj : Disjoint H W)
    (large : n + 3*k + 6*q*k ≤ H.card + W.card) :
    (H \ G).card ≤ k := by
  have step := state.steps
  have cost := state.cost
  have budget : 2*q*(H \ G).card ≤ 6*q*k := by
    rw [show 6*q*k = 2*q*(3*k) by ring]
    exact Nat.mul_le_mul_left _ step
  have size := card_sdiff_add_card_eq_card state.sub
  have hv : n ≤ (G ∪ V).card := by
    rw [card_union_of_disjoint ((disjoint_of_subset_left state.sub disj).mono_right state.pool)]
    omega
  have hgnd : ((↑(G ∪ V)) : Set E) ⊆ M.E := by
    rw [coe_union]
    exact Set.union_subset ((coe_subset.mpr state.sub).trans gH)
      ((coe_subset.mpr state.pool).trans gW)
  have hlow := projectRankLower hg hgnd
  rw [min_eq_right (show n-k ≤ (G ∪ V).card by omega), coe_union] at hlow
  have h := (add_le_add_left hlow (↑(H \ G).card : ℕ∞)).trans state.drop
  rw [← ENat.natCast_add] at h
  have := ENat.natCast_le_natCast.mp h
  omega

/-- A set of deletions with too few successful replacements gives a
strictly smaller candidate and consumes only its allotted budget. -/
theorem WithinBudget.prune (state : WithinBudget M n k q H W G V)
    (bound : (H \ G).card ≤ k) (gW : (W : Set E) ⊆ M.E)
    (many : 6*q*k < W.card)
    {Z : Finset E} (sub : Z ⊆ G) (small : Z.card ≤ 2*k)
    {A : Set E} (span : M.Spanning ((G : Set E) ∪ A))
    {W' : Finset E} (loss : (V \ W').card ≤ q * Z.card)
    (few : (savingChoices M G Z A W').card ≤ q * Z.card) :
    ∃ V', V' ⊆ W' ∧ WithinBudget M n k q H W (G \ Z) V' := by
  let R := (V \ W') ∪ savingChoices M G Z A W'
  let V' := V \ R
  have cuts : (H \ (G \ Z)).card = Z.card + (H \ G).card := by
    have h₁ := card_sdiff_add_card_eq_card state.sub
    have h₂ := card_sdiff_add_card_eq_card sub
    have h₃ := card_sdiff_add_card_eq_card
      ((show G \ Z ⊆ G from sdiff_subset).trans state.sub)
    omega
  have steps : (H \ (G \ Z)).card ≤ 3*k := by omega
  have cost : W.card ≤ V'.card + 2*q*(H \ (G \ Z)).card := by
    have hR : R.card ≤ 2*q*Z.card := by
      have h := card_union_le (V \ W') (savingChoices M G Z A W')
      change ((V \ W') ∪ savingChoices M G Z A W').card ≤ _
      rw [Nat.mul_assoc, two_mul]
      exact h.trans (Nat.add_le_add loss few)
    have hV : V.card ≤ V'.card + R.card := card_le_card_sdiff_add_card
    have h := state.cost
    rw [cuts, Nat.mul_add]
    omega
  have pos : V'.Nonempty := by
    have h : 2*q*(H \ (G \ Z)).card ≤ 6*q*k := by
      rw [show 6*q*k = 2*q*(3*k) by ring]
      exact Nat.mul_le_mul_left _ steps
    exact card_pos.mp (by omega)
  have subV : V' ⊆ V := sdiff_subset
  have bad (w : E) (hw : w ∈ V') : ¬ SavesDeletion M G Z A w := by
    obtain ⟨hv,hn⟩ := mem_sdiff.mp hw
    have hw' : w ∈ W' := by
      by_contra no
      exact hn (mem_union_left _ (mem_sdiff.mpr ⟨hv, no⟩))
    exact fun h => hn (mem_union_right _ (mem_savingChoices.mpr ⟨hw', h⟩))
  have remaining : V' ⊆ W' := by
    intro x hx
    obtain ⟨h,nh⟩ := mem_sdiff.mp hx
    by_contra no
    exact nh (mem_union_left _ (mem_sdiff.mpr ⟨h,no⟩))
  refine ⟨V', remaining, sdiff_subset.trans state.sub, subV.trans state.pool, steps, cost, ?_⟩
  have hdrop := pruningRankDrop sub span
    ((coe_subset.mpr (subV.trans state.pool)).trans gW) pos bad
  have hmono := M.eRk_mono (Set.union_subset_union_right (G : Set E) (coe_subset.mpr subV))
  rw [cuts, ENat.natCast_add, ← add_assoc]
  exact (add_le_add_left (hdrop.trans hmono) _).trans state.drop

/-- Exceptional-row projection (Part I, §§2 and 4). With q rounded up from
ηn, choose G once. For every column A spanning together with G, every test
Z and every subsequent loss of at most k entries from the exceptional row,
more than q times the test size choices allow one deletion.

The proof minimizes G among witnesses retaining enough rank drop and
enough choices. The set V in a witness plays the role of the surviving
part of W in the intersection of the recorded hyperplanes. -/
theorem exceptionalProjection (rk : M.eRank = n) (hg : Girth M n k)
    (gH : (H : Set E) ⊆ M.E) (gW : (W : Set E) ⊆ M.E)
    (disj : Disjoint H W) (kq : k ≤ q) (many : 6*q*k < W.card)
    (large : n + 3*k + 6*q*k ≤ H.card + W.card) :
    ∃ G : Finset E, G ⊆ H ∧ (H \ G).card ≤ k ∧
      (n : ℕ∞) ≤ M.eRk G + (((n - H.card) + 2*k : ℕ) : ℕ∞) ∧
      M.eRk H ≤ M.eRk G + k ∧
      ∀ (A : Set E), M.Spanning ((G : Set E) ∪ A) →
      ∀ Z : Finset E, Z ⊆ G → Z.Nonempty → Z.card ≤ 2*k →
      ∀ W' : Finset E, (W \ W').card ≤ k →
        q * Z.card < (savingChoices M G Z A W').card := by
  classical
  let eligible (G : Finset E) := ∃ V, WithinBudget M n k q H W G V
  let search := H.powerset.filter eligible
  have start : H ∈ search := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl H), W, Subset.refl H, Subset.refl W,
      by simp, by simp, ?_⟩
    simpa [rk] using
      M.eRk_le_eRank ((H : Set E) ∪ W)
  obtain ⟨G, hG, minG⟩ := exists_min_image search card ⟨H, start⟩
  obtain ⟨V, state⟩ := (mem_filter.mp hG).2
  have sub := state.sub
  have bound := state.bound hg gH gW disj large
  refine ⟨G, sub, bound, ?_, ?_, ?_⟩
  · have low := projectRankLower hg ((coe_subset.mpr sub).trans gH)
    have size := card_sdiff_add_card_eq_card sub
    refine le_trans ?_ (add_le_add_left low _)
    rw [← ENat.natCast_add, ENat.natCast_le_natCast]
    omega
  · have h := M.eRk_union_le_eRk_add_encard (G : Set E) ↑(H \ G)
    have eq : (G : Set E) ∪ ↑(H \ G) = (H : Set E) := by
      rw [← coe_union, union_sdiff_of_subset sub]
    rw [eq, Set.encard_coe_eq_coe_finsetCard] at h
    exact h.trans (add_le_add_right (ENat.natCast_le_natCast.mpr bound) _)
  intro A span Z subZ nonempty small W' loss
  have budget : (W \ W').card ≤ q * Z.card := by
    have nz := card_pos.mpr nonempty
    exact (loss.trans kq).trans (Nat.le_mul_of_pos_right q nz)
  by_contra! few
  have left := (card_le_card (sdiff_subset_sdiff state.pool (Subset.refl _))).trans budget
  obtain ⟨V', _, state'⟩ := state.prune bound gW many subZ small span left few
  have mem : G \ Z ∈ search :=
    mem_filter.mpr ⟨mem_powerset.mpr state'.sub, V', state'⟩
  exact (card_lt_card (sdiff_ssubset subZ nonempty)).not_ge (minG _ mem)

end RotaHighGirth.Growing
