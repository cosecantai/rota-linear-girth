module
public import RotaHighGirth.LossSupport

/-! Local structure of improving paths and failed arrivals. If inserting x
at the position of y costs rank, the closure equals that of A minus y.
All of x's necessary support belongs to fixed or reachable entries. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

variable {U A C F X Y W R : Finset E} {x y : E}

def removable (M : Matroid E) (A : Finset E) (x : E) :=
  x ∈ M.closure (A.erase x)

def replaced (A : Finset E) (x y : E) := insert x (A.erase y)

def loses (M : Matroid E) (A : Finset E) (x y : E) :=
  rank M (replaced A x y) < rank M A

theorem Law.start (d : Law M U n k) (sub : A ⊆ U) (inc : F ⊆ A)
    (ind : M.Indep F) (deficit : rank M A < A.card) :
    ∃ x ∈ A \ F, removable M A x := by
  by_contra! bad
  have step := d.essentialDrop sub (show A \ F ⊆ A from sdiff_subset) bad
  have eq : A \ (A \ F) = F := by
    ext y
    by_cases h : y ∈ F
    · simp [h,inc h]
    simp [h]
  rw [eq,rank_indep.mpr ind] at step
  have := card_sdiff_add_card_eq_card inc
  omega

theorem gainOne (h : x ∈ A) (free : removable M A x) (g : y ∈ M.E)
    (escape : y ∉ M.closure A) : rank M (replaced A y x) = rank M A + 1 := by
  unfold replaced
  rw [rankInsert g (fun hy => escape (M.closure_subset_closure
    (coe_subset.mpr (erase_subset x A)) hy)),rankErase h (fun ess => ess.2 free)]

theorem loses.cost (h : loses M A x y) (hy : y ∈ A) :
    rank M (replaced A x y) + 1 = rank M A := by
  have le := rankSwapLower (M:=M) hy x
  unfold loses replaced at *
  omega

theorem loses.essential (h : loses M A x y) (hy : y ∈ A) :
    y ∉ M.closure (A.erase y) := by
  intro mem
  have le := (rankSwapLower (M:=M) hy x).1
  rw [rankErase hy (fun ess => ess.2 mem)] at le
  exact h.not_ge le

theorem loses.inside (h : loses M A x y) (hy : y ∈ A) (g : x ∈ M.E) :
    x ∈ M.closure (A.erase y) := by
  by_contra outside
  have le := (rankSwapLower (M:=M) hy x).2
  rw [← rankInsert g outside] at le
  exact h.not_ge le

theorem loses.span (h : loses M A x y) (hy : y ∈ A) (g : x ∈ M.E) :
    M.closure (replaced A x y) = M.closure (A.erase y) := by
  rw [replaced,coe_insert,closure_insert_eq_of_mem_closure (h.inside hy g)]

def Serves (M : Matroid E) (A F R : Finset E) (x y : E) :=
  y ∈ A ∧ loses M A x y ∧
    ∀ z ∈ (A.erase y) \ F, removable M (replaced A x y) z → z ∈ R

theorem Serves.spans (h : Serves M A F R x y) (d : Law M U n k)
    (su : A ⊆ U) (xu : x ∈ U) (outside : x ∉ A) :
    x ∈ M.closure (F ∪ R : Finset E) := by
  let C := A.erase y
  let X := C \ (F ∪ R)
  have ex (z) (hz : z ∈ X) : z ∉ M.closure ((insert x C).erase z) := by
    obtain ⟨hc,miss⟩ := mem_sdiff.mp hz
    exact fun free => miss (mem_union_right _ (h.2.2 z
      (mem_sdiff.mpr ⟨hc,fun g => miss (mem_union_left _ g)⟩) free))
  have le : C \ X ⊆ F ∪ R := by
    intro z hz
    obtain ⟨hc,miss⟩ := mem_sdiff.mp hz
    exact by_contra fun no => miss (mem_sdiff.mpr ⟨hc,no⟩)
  have inside := h.2.1.inside h.1 (d.ground xu)
  exact M.closure_subset_closure (coe_subset.mpr le)
    (d.support ((erase_subset ..).trans su) sdiff_subset xu
      (fun g => outside (mem_of_mem_erase g)) inside ex)

theorem Law.broad (d : Law M U n k) (su : A ⊆ U) (cap : F.card ≤ 3*k)
    (fu : F ⊆ A) (ru : R ⊆ A) (sub : Y ⊆ U) (sep : Disjoint A Y)
    (many : k < Y.card) (paths : ∀ x ∈ Y, ∃ y, Serves M A F R x y) :
    n ≤ R.card + 4*k := by
  have span : (↑Y:Set E) ⊆ M.closure (F ∪ R : Finset E) := by
    intro x hx
    obtain ⟨y,h⟩ := paths x hx
    exact h.spans d su (sub hx) (fun g => disjoint_left.mp sep g hx)
  by_contra! small
  have le := card_union_le F R
  have us := union_subset fu ru
  exact many.not_ge (d.outside (us.trans su) (by omega) sub (sep.mono_left us) span)

theorem Law.first (d : Law M U n k) (su : A ⊆ U) (cap : F.card ≤ 3*k)
    (fu : F ⊆ A) (ru : R ⊆ A) (xu : x ∈ U) (outside : x ∉ A)
    (h : Serves M A F R x y)
    (long : ∀ T ⊆ A, T.card ≤ n/(3*(k+2)) → x ∉ M.closure T) :
    n/(3*(k+2)) < R.card + 3*k := by
  have span := h.spans d su xu outside
  by_contra! small
  exact long _ (union_subset fu ru) ((card_union_le F R).trans (by omega)) span

end RotaHighGirth.Growing.Loss
