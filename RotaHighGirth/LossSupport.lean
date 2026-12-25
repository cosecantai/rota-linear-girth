module
public import RotaHighGirth.LossArray
public import RotaHighGirth.GrowingAllocation

/-! Rank-loss consequences for the improving-path argument. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

variable {U A C X Y W : Finset E} {x y : E}

structure Law (M : Matroid E) (U : Finset E) (n k : ℕ) : Prop where
  rk : M.eRank = n
  ample : n ≤ U.card
  ground : (↑U : Set E) ⊆ M.E
  nonloop : ∀ x ∈ U, rank M {x} = 1
  loss : ∀ A ⊆ U, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A

theorem Law.nullity (d : Law M U n k) (sub : A ⊆ U) (small : A.card ≤ n) :
    A.card ≤ rank M A + k := by
  obtain ⟨T,inc,tu,sz⟩ := exists_subsuperset_card_eq sub small d.ample
  have lb := d.loss _ tu sz
  have eq : (↑T : Set E) = (↑A : Set E) ∪ ↑(T \ A) := by
    rw [← coe_union,union_sdiff_of_subset inc]
  rw [eq] at lb
  have le := lb.trans (M.eRk_union_le_eRk_add_encard A (↑(T \ A) : Set E))
  rw [Set.encard_coe_eq_coe_finsetCard,← rankCast,← Nat.cast_add,ENat.natCast_le_natCast] at le
  have := card_sdiff_add_card_eq_card inc
  omega

theorem unionRank (h : (↑Y : Set E) ⊆ M.closure A) : rank M (A ∪ Y) = rank M A := by
  apply Nat.cast_injective (R:=ℕ∞)
  rw [rankCast,rankCast,coe_union]
  exact le_antisymm ((M.eRk_mono (Set.union_subset_union Set.Subset.rfl h)).trans_eq
    (by rw [M.eRk_union_closure_right_eq,Set.union_self])) (M.eRk_mono Set.subset_union_left)

theorem Law.outside (d : Law M U n k) (sub : A ⊆ U) (sm : A.card + (k+1) ≤ n)
    (yu : Y ⊆ U) (dis : Disjoint A Y) (inside : (↑Y : Set E) ⊆ M.closure A) :
    Y.card ≤ k := by
  by_contra! large
  obtain ⟨T,inc,sz⟩ := exists_subset_card_eq large
  have size := card_union_of_disjoint (dis.mono_right inc)
  have le := d.nullity (union_subset sub (inc.trans yu)) (by omega)
  rw [unionRank ((coe_subset.mpr inc).trans inside)] at le
  have := rank_le (M:=M) (A:=A)
  omega

theorem Law.essentialDrop (d : Law M U n k) (sub : A ⊆ U) (inc : X ⊆ A)
    (out : ∀ x ∈ X, x ∉ M.closure (A.erase x)) :
    rank M (A \ X) + X.card = rank M A := by
  induction X using Finset.induction_on with
  | empty => simp
  | @insert x X new ih =>
    have hx := inc (mem_insert_self ..)
    have hX := (subset_insert x X).trans inc
    have prev := ih hX (fun y hy => out y (mem_insert_of_mem hy))
    have eq : insert x (A \ insert x X) = A \ X := by
      ext y
      by_cases e : y = x <;> simp [e,new,hx]
    have s : A \ insert x X ⊆ A.erase x := by
      intro y hy
      obtain ⟨a,b⟩ := mem_sdiff.mp hy
      exact mem_erase.mpr ⟨fun e => b (mem_insert.mpr (Or.inl e)),a⟩
    have up := rankInsert (M:=M) (A:=A \ insert x X) (d.ground (sub hx))
      (fun h => out x (mem_insert_self ..) (M.closure_subset_closure (coe_subset.mpr s) h))
    rw [eq] at up
    rw [card_insert_of_notMem new]
    omega

/-- If all entries in X are essential after adding y, then y can be
spanned using only the original entries outside X. -/
theorem Law.support (d : Law M U n k) (sub : A ⊆ U) (inc : X ⊆ A)
    (ground : y ∈ U) (new : y ∉ A) (dep : y ∈ M.closure A)
    (out : ∀ x ∈ X, x ∉ M.closure ((insert y A).erase x)) :
    y ∈ M.closure (↑(A \ X) : Set E) := by
  by_contra absent
  have step := d.essentialDrop (insert_subset ground sub) (inc.trans (subset_insert ..)) out
  have eq : insert y A \ X = insert y (A \ X) := by
    ext x
    by_cases e : x = y
    · simp [e,show y ∉ X from fun h => new (inc h)]
    simp [e]
  have prev := d.essentialDrop sub inc (fun x hx h =>
    out x hx (M.closure_subset_closure (coe_subset.mpr (erase_subset_erase x (subset_insert y A))) h))
  have same : rank M (insert y A) = rank M A := by
    apply Nat.cast_injective (R:=ℕ∞)
    rw [rankCast,rankCast,coe_insert,← M.eRk_closure_eq (insert y (↑A : Set E)),
      closure_insert_eq_of_mem_closure dep,M.eRk_closure_eq]
  rw [eq,rankInsert (d.ground ground) absent,same] at step
  omega

theorem Law.shared (d : Law M U n k) (hx : x ∈ U)
    (left : x ∈ M.closure A) (right : x ∈ M.closure C) :
    rank M (A ∪ C) + 1 ≤ rank M A + rank M C := by
  have sm := M.eRk_inter_add_eRk_union_le (M.closure A) (M.closure C)
  rw [M.eRk_closure_eq,M.eRk_closure_eq,← rankCast,← rankCast,← Nat.cast_add] at sm
  have single : M.eRk ({x} : Set E) ≤ M.eRk (M.closure A ∩ M.closure C) :=
    M.eRk_mono (Set.singleton_subset_iff.mpr ⟨left,right⟩)
  have e : M.eRk ({x} : Set E) = 1 := by
    rw [← coe_singleton,← rankCast,d.nonloop x hx,Nat.cast_one]
  rw [e] at single
  have union : M.eRk (A ∪ C : Finset E) ≤ M.eRk (M.closure A ∪ M.closure C) := by
    rw [coe_union,M.eRk_union_closure_right_eq,M.eRk_union_closure_left_eq]
  have a := (add_le_add single union).trans sm
  rw [← rankCast,add_comm,← Nat.cast_succ,ENat.natCast_le_natCast] at a
  exact a

theorem Law.shortCount {I : Type*} (d : Law M U n k) (hx : x ∈ U)
    (S : Finset I) (C : I → Finset E)
    (inside : ∀ i ∈ S, x ∈ M.closure (C i))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (C i) (C j)) :
    rank M (S.biUnion C) + S.card ≤ (∑ i ∈ S, (C i).card) + 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (rank_le (M:=M) (A:=∅)).trans (by simp : (∅ : Finset E).card ≤ 1)
  | @insert i S fresh ih =>
    have h := ih (fun j hj => inside j (mem_insert_of_mem hj))
      (fun j hj l hl => dis j (mem_insert_of_mem hj) l (mem_insert_of_mem hl))
    rw [biUnion_insert,card_insert_of_notMem fresh,sum_insert fresh]
    have c := rank_le (M:=M) (A:=C i)
    by_cases non : S.Nonempty
    · obtain ⟨j,hj⟩ := non
      have r : x ∈ M.closure (S.biUnion C) :=
        M.closure_subset_closure (coe_subset.mpr (subset_biUnion_of_mem C hj))
          (inside j (mem_insert_of_mem hj))
      have step := d.shared hx (inside i (mem_insert_self ..)) r
      omega
    rw [not_nonempty_iff_eq_empty.mp non]
    simpa using c

theorem Law.short {I : Type*} (d : Law M U n k) (hx : x ∈ U)
    (S : Finset I) (C : I → Finset E)
    (inside : ∀ i ∈ S, x ∈ M.closure (C i))
    (sub : ∀ i ∈ S, C i ⊆ U)
    (small : ∀ i ∈ S, (C i).card ≤ n/(3*(k+2)))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (C i) (C j)) :
    S.card ≤ k+1 := by
  by_contra! bad
  obtain ⟨T,t,size⟩ := exists_subset_card_eq bad
  have sep : (↑T : Set I).PairwiseDisjoint C :=
    fun i hi j hj => dis i (t hi) j (t hj)
  have le := d.shortCount hx T C (fun i hi => inside i (t hi))
    (fun i hi j hj => dis i (t hi) j (t hj))
  rw [← card_biUnion sep] at le
  have bd : (T.biUnion C).card ≤ n := by
    rw [card_biUnion sep]
    refine (sum_le_sum (fun i hi => small i (t hi))).trans ?_
    rw [sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul_right _ (show T.card ≤ 3*(k+2) by omega)).trans
      (Nat.mul_div_le n _)
  have nu := d.nullity (biUnion_subset.mpr fun i hi => sub i (t hi)) bd
  omega

theorem Law.intersection (d : Law M U n k)
    (su : A ⊆ U) (size : A.card = n)
    (sub : X ⊆ A) (many : k < X.card)
    (out : ∀ x ∈ X, x ∉ M.closure (A.erase x))
    (yu : Y ⊆ U) (sep : Disjoint A Y)
    (common : ∀ x ∈ X, (↑Y : Set E) ⊆ M.closure (A.erase x)) :
    Y.card ≤ k := by
  have essential : ∀ x ∈ X, x ∉ M.closure ((A ∪ Y).erase x) := by
    intro x hx
    have ne := disjoint_left.mp sep (sub hx)
    have eq : (A ∪ Y).erase x = A.erase x ∪ Y := by
      ext z
      by_cases e : z = x <;> simp [e,ne]
    rw [eq,coe_union]
    apply mt _ (out x hx)
    have g := (coe_subset.mpr ((erase_subset x A).trans su)).trans d.ground
    exact fun h => M.closure_closure (A.erase x) ▸ M.closure_subset_closure
      (Set.union_subset (M.subset_closure _ g) (common x hx)) h
  have drop := d.essentialDrop (union_subset su yu) (sub.trans subset_union_left) essential
  have eq : (A ∪ Y) \ X = (A \ X) ∪ Y := by
    ext z
    by_cases e : z ∈ X
    · simp [e,disjoint_left.mp sep (sub e)]
    simp [e]
  rw [eq] at drop
  have ub := rankBound d.rk (A ∪ Y)
  have le : ((A \ X) ∪ Y).card < n := by
    by_contra! big
    obtain ⟨W,w,sz⟩ := exists_subset_card_eq big
    have nu := d.nullity (w.trans (union_subset (sdiff_subset.trans su) yu)) sz.le
    have r := rankMono (M:=M) w
    omega
  have nu := d.nullity (union_subset (sdiff_subset.trans su) yu) le.le
  rw [card_union_of_disjoint (sep.mono_left sdiff_subset)] at nu
  have := card_sdiff_add_card_eq_card sub
  omega

end RotaHighGirth.Growing.Loss
