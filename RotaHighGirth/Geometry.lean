module

public import RotaHighGirth.Grid

@[expose] public section
namespace RotaHighGirth

open Finset Matroid
variable {E I : Type*} {n : ℕ} {M : Matroid E}

/-- The girth requirement is on original labels, without introducing copies. -/
def HighGirth (M : Matroid E) (n : ℕ) : Prop :=
  ∀ C : Set E, M.IsCircuit C → (n - 1 : ℕ) ≤ C.encard

theorem baseSize {A : Finset E} (rk : M.eRank = n) (ha : M.IsBase A) : A.card = n := by
  have h := ha.encard_eq_eRank
  rw [Set.encard_coe_eq_coe_finsetCard, rk] at h
  exact Nat.cast_injective h

theorem baseOfSize {A : Finset E} (rk : M.eRank = n)
    (size : A.card = n) (ha : M.Indep A) : M.IsBase A := by
  apply ha.isBase_of_eRk_ge A.finite_toSet
  rw [ha.eRk_eq_encard, Set.encard_coe_eq_coe_finsetCard, size, rk]

variable [DecidableEq E]

/-- Within the restriction to A, deletion of this member lowers rank. -/
def Essential (M : Matroid E) (A : Finset E) (x : E) : Prop :=
  x ∈ A ∧ x ∉ M.closure (A.erase x)

/-- If a set is dependent, its coloops are disjoint from any one circuit.
For a column this leaves at most one, for a column plus one label at most two. -/
theorem essentialBound (hg : HighGirth M n) {A : Finset E}
    (dep : M.Dep A) (S : Finset I) (a : I → E) (inj : Set.InjOn a S)
    (h : ∀ i ∈ S, Essential M A (a i)) : S.card + (n-1) ≤ A.card := by
  obtain ⟨C,hC,hcirc⟩ := dep.exists_isCircuit_subset
  have hfin := A.finite_toSet.subset hC
  have low : n-1 ≤ hfin.toFinset.card := by
    have h1 := hg _ hcirc
    rw [← hfin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard] at h1
    exact ENat.natCast_le_natCast.mp h1
  have sub : S.image a ⊆ A \ hfin.toFinset := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    refine mem_sdiff.mpr ⟨(h i hi).1,fun hc => (h i hi).2 ?_⟩
    rw [coe_erase]
    exact M.closure_subset_closure (Set.sdiff_subset_sdiff_left hC)
      (hcirc.mem_closure_sdiff_singleton_of_mem (hfin.mem_toFinset.mp hc))
  have le := card_le_card sub
  rw [card_image_iff.mpr inj] at le
  have sum := card_sdiff_add_card_eq_card ((Set.Finite.toFinset_subset (hs := hfin)).mpr hC)
  omega

omit [DecidableEq E] in
/-- More than n labels in a rank-n matroid force dependence. -/
theorem tooLarge (rk : M.eRank = n) {A : Finset E} (size : n < A.card)
    (ground : (A : Set E) ⊆ M.E) : M.Dep A := by
  apply (not_indep_iff ground).mp
  intro hi
  have h := hi.encard_le_eRank
  rw [Set.encard_coe_eq_coe_finsetCard, rk] at h
  exact size.not_ge (ENat.natCast_le_natCast.mp h)

/-- Lemma 3.1, with labels indexed by any injective subfamily of a basis. -/
theorem twoExceptions (rk : M.eRank = n) (hg : HighGirth M n) {B : Finset E}
    (basis : M.IsBase B) {z : E} (hz : z ∈ M.E) (hout : z ∉ B)
    (S : Finset I) (b : I → E) (inj : Set.InjOn b S)
    (mem : ∀ i ∈ S, b i ∈ B)
    (inside : ∀ i ∈ S, z ∈ M.closure (B.erase (b i))) : S.card ≤ 2 := by
  have size : (insert z B).card = n+1 := by rw [card_insert_of_notMem hout, baseSize rk basis]
  have ground : (↑(insert z B) : Set E) ⊆ M.E := by
    rw [coe_insert]
    exact Set.insert_subset hz basis.subset_ground
  suffices hh : ∀ i ∈ S, Essential M (insert z B) (b i) by
    have := essentialBound hg (tooLarge rk (by omega) ground) S b inj hh
    omega
  intro i hi
  refine ⟨mem_insert_of_mem (mem i hi),?_⟩
  have ne : b i ≠ z := fun e => hout (e ▸ mem i hi)
  rw [erase_insert_of_ne ne.symm, coe_insert, closure_insert_eq_of_mem_closure (inside i hi),
    coe_erase]
  exact basis.indep.notMem_closure_sdiff_of_mem (mem i hi)

/-- Lemma 3.2. Fix the omitted label x. Each outgoing aᵢ is a coloop of
(A - x) + p + q whenever Kᵢₓ contains both p and q. This gives the two-index
bound without a separate flat-intersection calculation. -/
theorem twoIntersections (rk : M.eRank = n) (hg : HighGirth M n)
    {A : Finset E} (ground : (A : Set E) ⊆ M.E) (size : A.card = n)
    {x p q : E} (hx : x ∈ A) (hp : p ∈ M.E) (hq : q ∈ M.E)
    (pa : p ∉ A) (qa : q ∉ A) (pq : p ≠ q)
    (S : Finset I) (a b : I → E) (inj : Set.InjOn a S)
    (mem : ∀ i ∈ S, a i ∈ A.erase x)
    (basis : ∀ i ∈ S, M.IsBase (insert (b i) (A.erase x) : Finset E))
    (inside : ∀ i ∈ S, {p,q} ⊆
      M.closure ((insert (b i) (A.erase x) : Finset E).erase (a i))) : S.card ≤ 2 := by
  let W := insert p (insert q (A.erase x))
  have hW : W.card = n+1 := by
    have := card_pos.mpr (show A.Nonempty from ⟨_,hx⟩)
    simp only [W,card_insert_of_notMem (show p ∉ insert q (A.erase x) by simp [pa,pq]),
      card_insert_of_notMem (show q ∉ A.erase x by simp [qa]),card_erase_of_mem hx]
    omega
  have gw : (W : Set E) ⊆ M.E := by
    rw [show W = _ from rfl, coe_insert, coe_insert]
    exact Set.insert_subset hp (Set.insert_subset hq ((coe_subset.mpr (erase_subset _ _)).trans ground))
  have hh (i : I) (hi : i ∈ S) : Essential M W (a i) := by
    let Z := insert (b i) (A.erase x)
    have az : a i ∈ Z := mem_insert_of_mem (mem i hi)
    refine ⟨mem_insert_of_mem (mem_insert_of_mem (mem i hi)),?_⟩
    have miss : a i ∉ M.closure (Z.erase (a i)) := by
      rw [coe_erase]
      exact (basis i hi).indep.notMem_closure_sdiff_of_mem az
    apply mt (fun h => M.closure_subset_closure_of_subset_closure
      (show (↑(W.erase (a i)) : Set E) ⊆ M.closure (Z.erase (a i)) from ?_) h) miss
    intro y hy
    obtain ⟨yne,yw⟩ := mem_erase.mp hy
    rcases mem_insert.mp yw with rfl|yw
    · exact inside i hi (by simp)
    rcases mem_insert.mp yw with rfl|yw
    · exact inside i hi (by simp)
    exact M.mem_closure_of_mem' (show y ∈ Z.erase (a i) from
      mem_erase.mpr ⟨yne,mem_insert_of_mem yw⟩) (ground (mem_erase.mp yw).2)
  have := essentialBound hg (tooLarge rk (by omega) gw) S a inj hh
  omega
end RotaHighGirth
