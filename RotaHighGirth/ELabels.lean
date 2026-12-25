module
public import RotaHighGirth.FMain
public import RotaHighGirth.ESuitable
public import RotaHighGirth.ESpreadWrapper

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset Matroid RotaSmallExcess
open scoped Classical
universe u
variable {E : Type u} [DecidableEq E] {M : Matroid E} {n k : ℕ} {B : Fin n → Finset E}

/-- A base supplies enough unused classes to test independence at the
single size stated in the paper, including when the rows overlap. -/
theorem exactSizeTest (nn : 0 < n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (test : ∀ S : Finset E, S ⊆ univ.biUnion B → S.card = n-k →
      Set.InjOn (fun e => M.closure {e}) S → M.Indep S)
    (C : Set E) (sub : C ⊆ ↑(univ.biUnion B))
    (inj : Set.InjOn (fun e => M.closure {e}) C) (circ : M.IsCircuit C) :
    (n-k+1 : ℕ) ≤ C.encard := by
  let f (x : E) := M.closure {x}
  let i : Fin n := ⟨0,nn⟩
  have base := rows i
  have bi : Set.InjOn f (B i) := by
    intro x hx y hy eq
    have xx : x ∈ M.closure {x} := M.subset_closure _
      (Set.singleton_subset_iff.mpr (base.subset_ground hx)) (Set.mem_singleton _)
    have xy : x ∈ M.closure {y} ∩ (↑(B i) : Set E) := ⟨by change x ∈ f y; rw [← eq]; exact xx,hx⟩
    rw [base.indep.closure_inter_eq_self_of_subset (Set.singleton_subset_iff.mpr hy)] at xy
    exact xy
  have fin := (univ.biUnion B).finite_toSet.subset sub
  let T := fin.toFinset
  have eq : (↑T : Set E) = C := fin.coe_toFinset
  rw [← eq,Set.encard_coe_eq_coe_finsetCard]
  apply ENat.natCast_le_natCast.mpr
  by_contra! bad
  let V := (B i).filter fun e => f e ∉ T.image f
  have ti : Set.InjOn f T := by rw [eq]; exact inj
  have all : Set.InjOn f (↑(T ∪ V) : Set E) := by
    intro x hx y hy e
    rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
    · exact ti a b e
    · exact ((mem_filter.mp b).2 (mem_image.mpr ⟨x,a,e⟩)).elim
    · exact ((mem_filter.mp a).2 (mem_image.mpr ⟨y,b,e.symm⟩)).elim
    exact bi (mem_filter.mp a).1 (mem_filter.mp b).1 e
  have many : n ≤ (T ∪ V).card := by
    rw [← card_image_iff.mpr all,← baseSize rk base,← card_image_iff.mpr bi]
    apply card_le_card
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
    rw [image_union]
    by_cases h : f x ∈ T.image f
    · exact mem_union_left _ h
    exact mem_union_right _ (mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩,rfl⟩)
  obtain ⟨S,ts,sv,size⟩ := exists_subsuperset_card_eq
    (show T ⊆ T ∪ V from subset_union_left) (show T.card ≤ n-k by omega) (by omega)
  have used : S ⊆ univ.biUnion B := by
    intro x hx
    rcases mem_union.mp (sv hx) with a|a
    · exact sub (eq ▸ (show x ∈ (↑T : Set E) from a))
    exact mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp a).1⟩
  apply circ.not_indep
  apply (test S used size (all.mono (by exact_mod_cast sv))).subset
  rw [← eq]
  exact_mod_cast ts

namespace ESpread
variable {H b : ℕ} {O G₀ : Grid n E} {L : Fin n → Finset (Fin n)}

theorem density (large : 2560000 ≤ H) (nn : H^200 ≤ n)
    (bases : ∀ i, (B i).card = n) (spread : Request.SpreadRows B (100*(n/H)))
    (small : b*H^300 ≤ n) (pres : Prescriptions B O L b (n/H))
    (init : Initial B G₀ (n/H) (n/H^20) (n/H) (n/H^20)) : DenseChoices B O L G₀ H := by
  intro G Z W X Y i pg
  have cap : H^100*b ≤ n := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega : 0 < H) (by decide))).trans small
  exact suitable_many pg init bases spread pres large nn cap

end ESpread
end RotaHighGirth.Growing
