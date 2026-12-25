module

public import RotaHighGirth.GrowingReserve
public import RotaHighGirth.GrowingRare

/-! Exact projected rows and columns, including the case of zero corank. -/

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid RotaRectangular
open scoped Classical
variable {E : Type*} {M : Matroid E} {n k : ℕ}
variable {A G H Y W : Finset E} {B : Fin n → Finset E}

/-- Rank of the projection, even when G is dependent. -/
theorem projectionRank (rk : M.eRank = n) (gG : (G : Set E) ⊆ M.E) :
    (M ／ (G : Set E)).eRank = (↑(n - rank M G : ℕ) : ℕ∞) := by
  obtain ⟨I, hi⟩ := M.exists_isBasis G gG
  obtain ⟨D, hd⟩ := (M ／ (G : Set E)).exists_isBase
  obtain ⟨ind, dis⟩ := hi.contract_indep_iff.mp hd.indep
  have span := ((contract_spanning_iff gG).mp hd.spanning).1
  have full : M.Spanning (D ∪ I) := by
    apply (spanning_iff_closure_eq ind.subset_ground).mpr
    rw [closure_union_congr_right hi.closure_eq_closure, span.closure_eq]
  have h := (ind.isBase_of_spanning full).encard_eq_eRank
  rw [Set.encard_union_eq (dis.symm.mono_right hi.subset), hd.encard_eq_eRank,
    hi.encard_eq_eRk, ← rankCast, rk] at h
  have le : rank M G ≤ n := by
    apply ENat.natCast_le_natCast.mp
    rw [rankCast, ← rk]
    exact M.eRk_le_eRank _
  apply ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top (rank M G))
  dsimp only
  rw [h, ← Nat.cast_add, Nat.sub_add_cancel le]

/-- Choose the initial projection of a row before pruning H. -/
theorem chooseProjection (row : M.IsBase (A : Set E)) (H : Finset E) :
    ∃ Y : Finset E, (M ／ (H : Set E)).IsBase Y ∧ Y ⊆ A := by
  obtain ⟨D, hd, ds⟩ := (row.spanning.contract (H : Set E)).exists_isBase_subset
  have sub : D ⊆ A := ds.trans Set.sdiff_subset
  have fin := A.finite_toSet.subset sub
  exact ⟨fin.toFinset, by rwa [fin.coe_toFinset], fun _ h => sub (fin.mem_toFinset.mp h)⟩

/-- After pruning, extend the chosen marks within the same row. -/
theorem extendProjection (row : M.IsBase (A : Set E)) (sub : G ⊆ H)
    (hy : (M ／ (H : Set E)).IsBase Y) (ys : Y ⊆ A) :
    ∃ D : Finset E, (M ／ (G : Set E)).IsBase D ∧ D ⊆ A ∧ Y ⊆ D := by
  have hi : (M ／ (G : Set E)).Indep Y := by
    have hh : (M ／ (G : Set E) ／ (H : Set E)).Indep Y := by
      rw [contract_contract, Set.union_eq_self_of_subset_left (coe_subset.mpr sub)]
      exact hy.indep
    exact hh.of_contract
  have hs : (↑Y : Set E) ⊆ (A : Set E) \ (G : Set E) :=
    fun _ h => ⟨ys h, (hi.subset_ground h).2⟩
  obtain ⟨D, hd, yd, ds⟩ :=
    hi.exists_isBase_subset_spanning (row.spanning.contract (G : Set E)) hs
  have da : D ⊆ A := ds.trans Set.sdiff_subset
  have fin := A.finite_toSet.subset da
  exact ⟨fin.toFinset, by rwa [fin.coe_toFinset], fun _ h => da (fin.mem_toFinset.mp h),
    fun _ h => fin.mem_toFinset.mpr (yd h)⟩

variable [DecidableEq E]
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

/-- The marks are bases of the contraction in every row and every column.
Unmarked positions can be rearranged separately later. -/
structure Reservation (M : Matroid E) (B : Fin n → Finset E) (G : Finset E)
    (O : Fin n → Fin n → E) (L : Fin n → Finset (Fin n)) : Prop where
  row : ∀ i, univ.image (fun j => O j i) = B i
  colSize : ∀ j, (L j).card = n - rank M G
  rowSize : ∀ i, (taken L i).card = n - rank M G
  inj : ∀ j, Set.InjOn (O j) ↑(L j)
  colBase : ∀ j, (M ／ (G : Set E)).IsBase ((L j).image (O j))
  rowBase : ∀ i, (M ／ (G : Set E)).IsBase ((taken L i).image fun j => O j i)

theorem Reservation.outside (p : Reservation M B G O L) {i j : Fin n}
    (h : i ∈ L j) : O j i ∉ G :=
  ((p.colBase j).subset_ground (mem_image_of_mem (O j) h)).2

theorem Reservation.span (p : Reservation M B G O L) (gG : (G : Set E) ⊆ M.E) (j : Fin n) :
    M.Spanning ((G : Set E) ∪ ↑((L j).image (O j))) := by
  rw [Set.union_comm]
  exact ((contract_spanning_iff gG).mp (p.colBase j).spanning).1

theorem Reservation.hMarks (p : Reservation M B G O L) (H : Finset E) (j : Fin n) :
    ((L j).image (O j) ∩ H).card ≤ (H \ G).card := by
  apply card_le_card
  intro x hx
  obtain ⟨h, hH⟩ := mem_inter.mp hx
  obtain ⟨i, hi, rfl⟩ := mem_image.mp h
  exact mem_sdiff.mpr ⟨hH, p.outside hi⟩

/-- At most k entries of a pool avoiding Y are marked in its row. -/
theorem Reservation.loss (p : Reservation M B G O L) (rk : M.eRank = n)
    (gH : (H : Set E) ⊆ M.E) (le : M.eRk H ≤ M.eRk G + k)
    (i : Fin n) (hy : (M ／ (H : Set E)).IsBase Y)
    (ys : Y ⊆ (taken L i).image (fun j => O j i)) (dis : Disjoint Y W) :
    (W ∩ (taken L i).image (fun j => O j i)).card ≤ k := by
  have yc := baseSize (projectionRank rk gH) hy
  rw [← rankCast, ← rankCast, ← Nat.cast_add, ENat.natCast_le_natCast] at le
  have size := card_sdiff_add_card_eq_card ys
  have bd : ((taken L i).image (fun j => O j i)).card ≤ n - rank M G :=
    card_image_le.trans_eq (p.rowSize i)
  refine (card_le_card (show W ∩ _ ⊆ (taken L i).image (fun j => O j i) \ Y from ?_)).trans ?_
  · exact fun _ h => mem_sdiff.mpr ⟨(mem_inter.mp h).2,
      (Finset.disjoint_left.mp dis.symm) (mem_inter.mp h).1⟩
  omega

/-- Exact rectangular reservation with the initial basis of the exceptional
row preserved. The zero-rank branch is included in rectangularOfScores. -/
theorem reserveExact (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (gH : (H : Set E) ⊆ M.E) (sub : G ⊆ H) (width : 36 * (n - rank M G) ≤ n)
    (i₀ : Fin n) (hy : (M ／ (H : Set E)).IsBase Y) (ys : Y ⊆ B i₀) :
    ∃ O L, Reservation M B G O L ∧ Y ⊆ (taken L i₀).image (fun j => O j i₀) := by
  let N := M ／ (G : Set E)
  let d := n - rank M G
  have nr : N.eRank = d := projectionRank rk ((coe_subset.mpr sub).trans gH)
  have pick (i : Fin n) : ∃ A : Finset E, N.IsBase A ∧ A ⊆ B i ∧ (i = i₀ → Y ⊆ A) := by
    by_cases hi : i = i₀
    · subst i
      obtain ⟨A, ha, hs, he⟩ := extendProjection (rows i₀) sub hy ys
      exact ⟨A, ha, hs, fun _ => he⟩
    obtain ⟨A, ha, hs⟩ := chooseProjection (rows i) G
    exact ⟨A, ha, hs, fun h => (hi h).elim⟩
  choose A ha hs he using pick
  let e (i : Fin n) := Fintype.equivFinOfCardEq (α := ↥(A i))
    ((Fintype.card_coe _).trans (baseSize nr (ha i)))
  let π (z : RotaRectangular.Occ n d) := ((e z.1).symm z.2).val
  have piBase (i : Fin n) : N.IsBase (Set.range fun a => π (i,a)) := by
    have eq : Set.range (fun a => π (i,a)) = (A i : Set E) := by
      ext x
      exact ⟨fun ⟨a,h⟩ => h ▸ ((e i).symm a).property,
        fun h => ⟨e i ⟨x,h⟩, by simp [π]⟩⟩
    rw [eq]
    exact ha i
  obtain ⟨Q,hq⟩ := rectangularOfScores N π (Nat.zero_lt_of_lt i₀.isLt)
    width nr piBase (fun pos => analytic pos width)
  choose dest hd using (fun z => hq.1.2 z (mem_univ _))
  have occ (z : RotaRectangular.Occ n d) (j : Fin n) : dest z = j ↔ z ∈ Q j :=
    ⟨fun h => h ▸ (hd z).1, fun h => ((hd z).2 j h).symm⟩
  let slot (i : Fin n) (a : Fin d) := dest (i,a)
  have inj (i : Fin n) : Function.Injective (slot i) := by
    intro a b h
    exact congrArg Prod.snd ((hq.2 (slot i b)).2.1 ((occ _ _).mp h) (hd (i,b)).1 rfl)
  have put (i : Fin n) := extendRow (baseSize rk (rows i)) (slot i) (inj i)
    (fun a => π (i,a)) (fun _ _ h => (e i).symm.injective (Subtype.ext h))
    (fun a => hs i ((e i).symm a).property)
  choose f hf putf using put
  let L (j : Fin n) := (Q j).image Prod.fst
  let O (j i : Fin n) := f i j
  have proj (j : Fin n) (z : RotaRectangular.Occ n d) (h : z ∈ Q j) : O j z.1 = π z := by
    rw [← (occ z j).mpr h]
    exact putf _ _
  have slots (i : Fin n) : taken L i = univ.image (slot i) := by
    ext j
    rw [mem_taken]
    constructor
    · intro hj
      obtain ⟨⟨v,a⟩,mem,rfl⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨a,mem_univ _,(occ _ _).mpr mem⟩
    · intro hj
      obtain ⟨a,_,rfl⟩ := mem_image.mp hj
      exact mem_image.mpr ⟨(i,a),(hd (i,a)).1,rfl⟩
  have marked (i : Fin n) : (taken L i).image (fun j => O j i) = A i := by
    rw [slots, image_image]
    ext x
    constructor
    · intro hx
      obtain ⟨a,_,rfl⟩ := mem_image.mp hx
      change f i (slot i a) ∈ A i
      rw [putf]
      exact ((e i).symm a).property
    · intro hx
      refine mem_image.mpr ⟨e i ⟨x,hx⟩, mem_univ _, ?_⟩
      change f i (slot i (e i ⟨x,hx⟩)) = x
      rw [putf]
      simp [π]
  refine ⟨O,L,⟨hf,?_,?_,?_,?_,?_⟩,by rw [marked]; exact he i₀ rfl⟩
  · intro j
    exact (card_image_iff.mpr (hq.2 j).2.1).trans (hq.2 j).1
  · intro i
    rw [slots, card_image_of_injective _ (inj i), card_univ, Fintype.card_fin]
  · intro j a h b l eq
    obtain ⟨x,hx,rfl⟩ := mem_image.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp l
    rw [proj j x hx,proj j y hy] at eq
    exact congrArg Prod.fst ((hq.2 j).2.2.1 hx hy eq)
  · intro j
    have eq : (↑((L j).image (O j)) : Set E) = π '' (Q j : Set (RotaRectangular.Occ n d)) := by
      unfold L
      rw [coe_image, coe_image, Set.image_image]
      exact Set.EqOn.image_eq (fun z h => proj j z h)
    rw [eq]
    exact (hq.2 j).2.2.2
  · intro i
    rw [marked]
    exact ha i

/-- Initial excess in a column, before placing any unmarked entries. -/
def projectedExcess (H : Finset E) (O : Fin n → Fin n → E)
    (L : Fin n → Finset (Fin n)) (j : Fin n) :=
  (H ∪ (L j).image (O j)).card - n

theorem Reservation.unionSize (p : Reservation M B G O L) (sub : G ⊆ H) (j : Fin n) :
    (H ∪ (L j).image (O j)).card = n + projectedExcess H O L j := by
  have dis : Disjoint G ((L j).image (O j)) := by
    apply Finset.disjoint_right.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    exact p.outside hi
  have bd := card_le_card (union_subset_union sub (Subset.refl ((L j).image (O j))))
  rw [card_union_of_disjoint dis, card_image_iff.mpr (p.inj j), p.colSize] at bd
  have le := rank_le (M := M) (A := G)
  unfold projectedExcess
  omega

theorem Reservation.excessEq (p : Reservation M B G O L) (sub : G ⊆ H) (j : Fin n) :
    n + projectedExcess H O L j + ((L j).image (O j) ∩ H).card =
      H.card + (n - rank M G) := by
  have eq := card_union_add_card_inter H ((L j).image (O j))
  rwa [p.unionSize sub, inter_comm H, card_image_iff.mpr (p.inj j), p.colSize] at eq

theorem Reservation.excessBound (p : Reservation M B G O L) (sub : G ⊆ H)
    (few : (H \ G).card ≤ k) (j l : Fin n) :
    projectedExcess H O L j ≤ projectedExcess H O L l + k := by
  have a := p.excessEq sub j
  have b := p.excessEq sub l
  have c := (p.hMarks H l).trans few
  omega

theorem Reservation.excessMean (p : Reservation M B G O L) (sub : G ⊆ H)
    (few : (H \ G).card ≤ k) (j : Fin n) :
    n * projectedExcess H O L j ≤ (∑ l, projectedExcess H O L l) + n * k := by
  have agg := sum_le_sum (s := univ) fun l _ => p.excessBound sub few j l
  rwa [sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at agg

/-- The projected excess and all unmarked entries outside H together
equal the total number of missing copies of labels of H. -/
theorem Reservation.excessTotal (p : Reservation M B G O L) (sub : G ⊆ H)
    (sizes : ∀ i, (B i).card = n) :
    (∑ j, projectedExcess H O L j) + (∑ i, (unplaced B O L i \ H).card) =
      ∑ e ∈ H, (n - freq B e) := by
  let R := unplaced B O L
  let S (j : Fin n) := (L j).image (O j)
  have part : PartialRows B R S O L := rowsFromMask sizes p.row p.inj
  have counts := sum_congr (s₁ := H) rfl fun e _ => part.frequencies e
  rw [sum_add_distrib, ← sumFrequency, ← sumFrequency, ← sumFrequency] at counts
  have col := sum_congr (s₁ := univ) rfl fun j _ => p.excessEq sub j
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const,
    card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at col
  have row (i : Fin n) : (R i \ H).card + (H ∩ R i).card + (n - rank M G) = n := by
    have h := part.sizes i
    rw [p.rowSize] at h
    rw [inter_comm, card_sdiff_add_card_inter]
    exact (Nat.add_comm ..).trans h
  have rows := sum_congr (s₁ := univ) rfl fun i _ => row i
  rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at rows
  have miss (e : E) : n - freq B e + freq B e = n :=
    Nat.sub_add_cancel ((card_le_univ _).trans_eq (Fintype.card_fin _))
  have all := sum_congr (s₁ := H) rfl fun e _ => miss e
  rw [sum_add_distrib, ← sumFrequency, sum_const, Nat.nsmul_eq_mul, mul_comm H.card] at all
  simp only [S, inter_comm H] at counts
  simp only [inter_comm H] at rows all
  rw [Nat.mul_add] at col
  change _ + (∑ i, (R i \ H).card) = _
  omega

end RotaHighGirth.Growing
