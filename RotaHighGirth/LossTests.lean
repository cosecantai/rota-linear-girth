module
public import RotaHighGirth.LossSlots

/-! Instantiate the clearance tests on the reserved grid. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

variable {a : ℝ} {D : Fin n → Finset E} {K : Set E} {i : Fin n} {b : ℕ}
  {O : Fin n → Fin n → E}

theorem Frozen.params (h : Frozen M B P k a) (rk : M.eRank = n)
    (r : Bounds n k a b) : Params M (available B P) n k b a := by
  refine ⟨rk,r.large,by have := r.large; omega,le_rfl,r.log.trans r.big,r.small,r.cost,?_,?_⟩
  · intro i
    exact ⟨by have := h.big i; omega,(card_le_card sdiff_subset).trans_eq (h.rows i)⟩
  intro i j ne
  exact (h.sep i j ne).mono sdiff_subset sdiff_subset

theorem Bounds.thin (r : Bounds n k a b) : 100*(3*k+1) ≤ n := by
  have a := r.small
  have c := r.cost
  have z := r.log.trans r.big
  exact_mod_cast (show 100*(3*(k:ℝ)+1) ≤ n by linarith [Nat.cast_nonneg (α:=ℝ) b])

theorem Frozen.len (h : Frozen M B P k a) (_r : Bounds n k a b) (j i) :
    n ≤ (others B P j i).length + (3*k+1) := by
  have := h.width j
  have le := card_le_card (show vacant B P j ⊆ insert i ((vacant B P j).erase i) from
    fun x hx => mem_insert.mpr (by by_cases e : x = i; exact Or.inl e; exact Or.inr (mem_erase.mpr ⟨e,hx⟩)))
  rw [card_insert_of_notMem (notMem_erase _ _)] at le
  simp only [others,length_toList]
  omega

theorem Frozen.testSupply (h : Frozen M B P k a) (r : Bounds n k a b) (j i)
    (cl : M.closure K = K) (inside : (↑(P j):Set E) ⊆ K) (pr : ¬ M.E ⊆ K) :
    9000*a*n ≤ ((misses (combined ((others B P j i).map (available B P))) K).card:ℝ) := by
  let T := (others B P j i).toFinset
  let D := available B P
  have exc : Tᶜ.card ≤ 3*k+1 := by
    have le := h.len r j i
    rw [card_compl,Fintype.card_fin,show T = (others B P j i).toFinset from rfl,
      List.toFinset_card_of_nodup (show (others B P j i).Nodup from nodup_toList _)]
    omega
  have few : (Tᶜ.biUnion D).card ≤ (3*k+1)*n := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _i ∈ Tᶜ, n := sum_le_sum fun i _ => (card_le_card sdiff_subset).trans_eq (h.rows i)
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ exc
  have inc : misses (univ.biUnion D) K ⊆ misses (T.biUnion D) K ∪ Tᶜ.biUnion D := by
    intro x hx
    obtain ⟨g,e⟩ := mem_filter.mp hx
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp g
    by_cases v : u ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_biUnion.mpr ⟨u,v,hu⟩,e⟩)
    exact mem_union_right _ (mem_biUnion.mpr ⟨u,mem_compl.mpr v,hu⟩)
  have le : ((misses (univ.biUnion D) K).card:ℝ) ≤
      (misses (T.biUnion D) K).card + (3*(k:ℝ)+1)*n := by
    exact_mod_cast (card_le_card inc).trans ((card_union_le ..).trans (Nat.add_le_add_left few _))
  rw [combinedMap]
  have high : 90000*a*n ≤ ((misses (univ.biUnion D) K).card:ℝ) := h.supply j K cl inside pr
  have cheap : 3*(k:ℝ)+1 ≤ 81000*a := by
    linarith [r.log,r.big,r.cost,Nat.cast_nonneg (α:=ℝ) b,Nat.cast_nonneg (α:=ℝ) k]
  change _ ≤ ((misses (T.biUnion D) K).card : ℝ)
  linarith [mul_le_mul_of_nonneg_right cheap (Nat.cast_nonneg n)]

def Frozen.makeTest (h : Frozen M B P k a) (r : Bounds n k a b)
    (seed : ∀ i, (columns B P i).image (fun j => O j i) = available B P i) (j i : Fin n) :
    Test M (available B P) n k a where
  U := available B P i
  G := P j
  L := others B P j i
  b := O j
  big := h.big i
  len := by have := h.len r j i; have := r.thin; omega
  nodup := nodup_toList _
  init := by
    intro u hu
    rw [← seed]
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,
      mem_of_mem_erase (mem_toList.mp hu)⟩,rfl⟩
  dis := by
    rw [combinedMap]
    apply disjoint_left.mpr
    intro z hz hv
    obtain ⟨u,hu,hzu⟩ := mem_biUnion.mp hv
    have ne : u ≠ i := (mem_erase.mp (mem_toList.mp (List.mem_toFinset.mp hu))).1
    exact disjoint_left.mp (h.sep i u ne.symm) (mem_sdiff.mp hz).1 (mem_sdiff.mp hzu).1
  loss := by
    intro A sub sz
    rw [combinedMap] at sub
    apply h.loss _ (sub.trans _) sz
    apply union_subset
    · exact sdiff_subset.trans (subset_biUnion_of_mem B (mem_univ i))
    exact biUnion_subset.mpr fun u _ => sdiff_subset.trans (subset_biUnion_of_mem B (mem_univ u))
  supply := fun _ => h.testSupply r j i

end RotaHighGirth.Growing.Loss
