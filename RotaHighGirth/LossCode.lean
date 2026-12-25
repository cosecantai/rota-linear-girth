module
public import RotaHighGirth.LossSupply

/-! Count the traces of flats on the finite pool by encoding a basis of
each trace. No assumption that the ambient ground set is finite. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

open Real
variable {D : Fin n → Finset E} {K : Set E} {U : Finset E}

def decode (M : Matroid E) (f : Fin n → Option U) : Set E :=
  M.closure {x | ∃ y : U, y.val = x ∧ some y ∈ Set.range f}

omit [DecidableEq E] in
theorem encode (rk : M.eRank = n) (cl : M.closure K = K) (U : Finset E) :
    ∃ f : Fin n → Option U, ∀ x ∈ U, x ∈ decode M f ↔ x ∈ K := by
  have sub : K ∩ (↑U : Set E) ⊆ M.E :=
    Set.inter_subset_left.trans (cl.symm.subset.trans (M.closure_subset_ground _))
  obtain ⟨I,hI⟩ := M.exists_isBasis _ sub
  let := (U.finite_toSet.subset (hI.subset.trans Set.inter_subset_right)).fintype
  have sz : Fintype.card I ≤ Fintype.card (Fin n) := by
    have size := hI.encard_eq_eRk.trans_le ((M.eRk_le_eRank _).trans_eq rk)
    rw [Set.encard_eq_coe_toFinset_card,ENat.natCast_le_natCast] at size
    simpa using size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le sz
  let val (x : I) : U := ⟨x.val,(hI.subset x.property).2⟩
  let f (i : Fin n) : Option U := if h : ∃ x, e x = i then some (val h.choose) else none
  have eq : {x | ∃ y : U, y.val = x ∧ some y ∈ Set.range f} = I := by
    ext x
    constructor
    · rintro ⟨y,rfl,i,hi⟩
      unfold f at hi
      split at hi
      next h =>
        have a := Option.some.inj hi
        rw [← a]
        exact h.choose.property
      contradiction
    intro hx
    let u : I := ⟨x,hx⟩
    refine ⟨val u,rfl,e u,?_⟩
    unfold f
    split
    next h => rw [e.injective h.choose_spec]
    next h => exact (h ⟨u,rfl⟩).elim
  refine ⟨f,fun x hx => ?_⟩
  rw [decode,eq,hI.closure_eq_closure]
  exact ⟨fun h => cl.subset (M.closure_subset_closure Set.inter_subset_left h),
    fun h => M.subset_closure _ sub ⟨h,hx⟩⟩

def Cover (D : Fin n → Finset E) (K : Set E) (a : ℝ) :=
  90000*a*n ≤ ∑ i, ((misses (D i) K).card:ℝ)

theorem traceEq (g : ∀ x ∈ univ.biUnion D, x ∈ H ↔ x ∈ K)
    (σ : Actions D) (S : Finset (Fin n × E)) (v : Valid D S) (a : ℝ) :
    (Cover D H a ↔ Cover D K a) ∧ omitted H σ S = omitted K σ S := by
  have localEq (i) (x) (hx : x ∈ D i) := g x (mem_biUnion.mpr ⟨i,mem_univ _,hx⟩)
  have eq (i) : misses (D i) H = misses (D i) K := by
    ext x
    by_cases hx : x ∈ D i
    · simp [misses,hx,localEq i x hx]
    simp [misses,hx]
  refine ⟨by simp [Cover,eq],?_⟩
  ext p
  obtain ⟨i,x⟩ := p
  by_cases h : (i,x) ∈ S
  · have hx := v _ h
    have e : atCell σ (i,x) ∈ D i := by rw [atCellEq _ hx]; exact Subtype.property _
    simp [omitted,h,localEq i _ e]
  simp [omitted,h]

end RotaHighGirth.Growing.Loss
