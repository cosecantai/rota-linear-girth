module

public import RotaHighGirth.Geometry

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid
variable {E I : Type*} {n k : ℕ} {M : Matroid E}

/-- Bound on circuit sizes on the ground set of the input matroid.
For the simplified-label statement one first restricts to the simplification. -/
def Girth (M : Matroid E) (n k : ℕ) : Prop :=
  ∀ C : Set E, M.IsCircuit C → (n - k + 1 : ℕ) ≤ C.encard

theorem smallIndep (hg : Girth M n k) {A : Finset E}
    (g : (A : Set E) ⊆ M.E) (le : A.card ≤ n-k) : M.Indep A := by
  rw [indep_iff_forall_subset_not_isCircuit g]
  intro C sub circ
  have h := (hg _ circ).trans (Set.encard_mono sub)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  have := ENat.natCast_le_natCast.mp h
  omega

variable [DecidableEq E]

/-- If a set is dependent, its coloops are disjoint from any one circuit.
For a column this leaves at most k−1, and for a column plus one label at most k. -/
theorem essentialBound (hg : Girth M n k) {A : Finset E}
    (dep : M.Dep A) (S : Finset I) (a : I → E) (inj : Set.InjOn a S)
    (h : ∀ i ∈ S, Essential M A (a i)) : S.card + (n-k+1) ≤ A.card := by
  obtain ⟨C,hC,hcirc⟩ := dep.exists_isCircuit_subset
  have hfin := A.finite_toSet.subset hC
  have low : n-k+1 ≤ hfin.toFinset.card := by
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

/-- Lemma 3.1, with labels indexed by any injective subfamily of a basis. -/
theorem twoExceptions (rk : M.eRank = n) (hg : Girth M n k) {B : Finset E}
    (basis : M.IsBase B) {z : E} (hz : z ∈ M.E) (hout : z ∉ B)
    (S : Finset I) (b : I → E) (inj : Set.InjOn b S)
    (mem : ∀ i ∈ S, b i ∈ B)
    (inside : ∀ i ∈ S, z ∈ M.closure (B.erase (b i))) : S.card ≤ k := by
  have size : (insert z B).card = n+1 := by rw [card_insert_of_notMem hout, baseSize rk basis]
  have ground : (↑(insert z B) : Set E) ⊆ M.E := by
    rw [coe_insert]
    exact Set.insert_subset hz basis.subset_ground
  suffices hh : ∀ i ∈ S, Essential M (insert z B) (b i) by
    have := Growing.essentialBound hg (tooLarge rk (by omega) ground) S b inj hh
    omega
  intro i hi
  refine ⟨mem_insert_of_mem (mem i hi),?_⟩
  have ne : b i ≠ z := fun e => hout (e ▸ mem i hi)
  rw [erase_insert_of_ne ne.symm, coe_insert, closure_insert_eq_of_mem_closure (inside i hi),
    coe_erase]
  exact basis.indep.notMem_closure_sdiff_of_mem (mem i hi)

/-- Lemma 3.2. Fix the omitted label x. Each outgoing aᵢ is a coloop of
(A - x) + p + q whenever Kᵢₓ contains both p and q. This gives the k-index
bound without a separate flat-intersection calculation. -/
theorem twoIntersections (rk : M.eRank = n) (hg : Girth M n k)
    {A : Finset E} (ground : (A : Set E) ⊆ M.E) (size : A.card = n)
    {x p q : E} (hx : x ∈ A) (hp : p ∈ M.E) (hq : q ∈ M.E)
    (pa : p ∉ A) (qa : q ∉ A) (pq : p ≠ q)
    (S : Finset I) (a b : I → E) (inj : Set.InjOn a S)
    (mem : ∀ i ∈ S, a i ∈ A.erase x)
    (basis : ∀ i ∈ S, M.IsBase (insert (b i) (A.erase x) : Finset E))
    (inside : ∀ i ∈ S, {p,q} ⊆
      M.closure ((insert (b i) (A.erase x) : Finset E).erase (a i))) : S.card ≤ k := by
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
  have := Growing.essentialBound hg (tooLarge rk (by omega) gw) S a inj hh
  omega
end RotaHighGirth.Growing
