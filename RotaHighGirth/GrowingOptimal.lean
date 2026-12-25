module

public import RotaHighGirth.GrowingGeometry
public import RotaHighGirth.Local
public import RotaHighGirth.GrowingDistance

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v w : Fin n}
variable {L : Fin n → Finset (Fin n)} {S : Finset (Fin n)} {x y : E}

noncomputable def rank (M : Matroid E) (A : Finset E) := (M.eRk A).toNat

omit [DecidableEq E] in
theorem rankCast (M : Matroid E) (A : Finset E) : (rank M A : ℕ∞) = M.eRk A := by
  apply ENat.natCast_toNat
  have h := M.eRk_le_encard (A : Set E)
  rw [Set.encard_coe_eq_coe_finsetCard] at h
  exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) h

omit [DecidableEq E] in
theorem rank_le (M : Matroid E) (A : Finset E) : rank M A ≤ A.card := by
  have h := M.eRk_le_encard (A : Set E)
  rw [Set.encard_coe_eq_coe_finsetCard,← rankCast] at h
  exact ENat.natCast_le_natCast.mp h

omit [DecidableEq E] in
theorem rank_indep {A : Finset E} : rank M A = A.card ↔ M.Indep A := by
  rw [indep_iff_eRk_eq_encard_of_finite A.finite_toSet,
    Set.encard_coe_eq_coe_finsetCard,← rankCast,Nat.cast_inj]

theorem rankErase {A : Finset E} (hx : x ∈ A) (free : ¬ Essential M A x) :
    rank M (A.erase x) = rank M A := by
  have mem : x ∈ M.closure (A.erase x) := by_contra fun no => free ⟨hx,no⟩
  apply Nat.cast_injective (R := ℕ∞)
  rw [rankCast,rankCast,← M.eRk_closure_eq (A.erase x),← M.eRk_closure_eq (A : Set E)]
  congr 1
  conv_rhs => rw [← insert_erase hx,coe_insert,closure_insert_eq_of_mem_closure mem]

theorem rankInsert {A : Finset E} (ground : y ∈ M.E) (out : y ∉ M.closure A) :
    rank M (insert y A) = rank M A + 1 := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [rankCast,coe_insert,eRk_insert_eq_add_one ⟨ground,out⟩,Nat.cast_add,rankCast,Nat.cast_one]

theorem rankSwapLower {A : Finset E} (hy : y ∈ A) (z : E) :
    rank M (A.erase y) ≤ rank M (insert z (A.erase y)) ∧
    rank M A ≤ rank M (A.erase y) + 1 := by
  constructor
  · apply ENat.natCast_le_natCast.mp
    rw [rankCast, rankCast]
    exact M.eRk_mono (coe_subset.mpr (subset_insert _ _))
  · have h := M.eRk_insert_le_add_one y (A.erase y)
    rw [← coe_insert,insert_erase hy,← rankCast,← rankCast] at h
    apply ENat.natCast_le_natCast.mp
    rwa [Nat.cast_add,Nat.cast_one]

/-- The manuscript's charge is linear above the first deficiency unit. -/
noncomputable def charge (M : Matroid E) (A : Finset E) := 2 * (A.card - rank M A) - 1

noncomputable def total (M : Matroid E) (G : Fin n → Fin n → E) :=
  ∑ j, charge M (cols G j)

def Keeps (L : Fin n → Finset (Fin n)) (O G : Fin n → Fin n → E) :=
  ∀ j, Set.EqOn (G j) (O j) (L j)

/-- Zero means global charge minimality. At level one we minimize
21 times charge plus distance. Each transfer spends two units of slack. -/
def nextLevel : ℕ → ℕ
  | 0 => 0
  | t+1 => t+2

theorem nextLevel_le (r : ℕ) : nextLevel r ≤ r+1 := by
  cases r <;> simp [nextLevel]

theorem moveCost (pg : Proper B G) (O : Fin n → Fin n → E)
    (p : Path (G u) (G v) S x y) :
    distance O (move G u v S) ≤ distance O G + 2 := by
  let H := move G u v S
  have add (A D : Finset E) (x y : E) :
      (insert y (A.erase x) \ D).card ≤ (A \ D).card + 1 := by
    refine le_trans (card_le_card ?_) (card_insert_le y (A \ D))
    intro z hz
    simp only [mem_sdiff,mem_insert,mem_erase] at hz ⊢
    tauto
  let other (F : Fin n → Fin n → E) :=
    ∑ j ∈ ((univ.erase u).erase v), (cols F j \ cols O j).card
  have eq (F : Fin n → Fin n → E) : distance O F = other F +
      (cols F v \ cols O v).card + (cols F u \ cols O u).card := by
    unfold distance other
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨p.distinct.symm,mem_univ _⟩),sum_erase_add _ _ (mem_univ _)]
  have same : other H = other G := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hv,h⟩ := mem_erase.mp hj
    dsimp [cols,H]
    rw [moveOther (mem_erase.mp h).1 hv]
  rw [eq,eq G,same,pg.moveFirst p,pg.moveSecond p]
  have := add (cols G v) (cols O v) y x
  have := add (cols G u) (cols O u) x y
  omega

structure Best (M : Matroid E) (B : Fin n → Finset E) (L : Fin n → Finset (Fin n))
    (O G : Fin n → Fin n → E) (r : ℕ := 0) : Prop where
  proper : Proper B G
  keep : Keeps L O G
  minimal : ∀ H, Proper B H → Keeps L O H →
    if r = 0 then total M G ≤ total M H else
      21*total M G + distance O G ≤ 21*total M H + distance O H + 2*(r-1)

theorem minimize (M : Matroid E) (pg : Proper B O) (L : Fin n → Finset (Fin n)) :
    ∃ G, Best M B L O G := by
  have ex : ∃ c : ℕ, ∃ G, Proper B G ∧ Keeps L O G ∧ total M G = c :=
    ⟨_,O,pg,fun _ _ _ => rfl,rfl⟩
  obtain ⟨G,ok,h,e⟩ := Nat.find_spec ex
  exact ⟨G,ok,h,fun H ph kh => e.trans_le (Nat.find_min' ex ⟨_,ph,kh,rfl⟩)⟩

theorem minimizeDistance (M : Matroid E) (pg : Proper B O) (L : Fin n → Finset (Fin n)) :
    ∃ G, Best M B L O G 1 := by
  let c (G : Fin n → Fin n → E) := 21*total M G + distance O G
  have ex : ∃ t : ℕ, ∃ G, Proper B G ∧ Keeps L O G ∧ c G = t :=
    ⟨_,O,pg,fun _ _ _ => rfl,rfl⟩
  obtain ⟨G,ok,h,e⟩ := Nat.find_spec ex
  refine ⟨G,ok,h,fun H ph kh => ?_⟩
  have le : c G ≤ c H := e.trans_le (Nat.find_min' ex ⟨_,ph,kh,rfl⟩)
  simpa [c] using le

variable {r : ℕ}

theorem Best.compare (opt : Best M B L O G r) (hr : r ≤ 10) (p : Path (G u) (G v) S x y)
    (ok : Disjoint S (L u ∪ L v)) :
    let H := move G u v S
    charge M (cols G u) + charge M (cols G v) ≤ charge M (cols H u) + charge M (cols H v) ∧
    (charge M (cols H u) + charge M (cols H v) ≤ charge M (cols G u) + charge M (cols G v) →
      Best M B L O H (nextLevel r)) := by
  let H := move G u v S
  have keep : Keeps L O H := by
    intro j i hi
    refine Eq.trans ?_ (opt.keep j hi)
    by_cases h : j = u ∨ j = v
    · apply moveOff ok j
      rcases h with rfl|rfl
      · exact mem_union_left _ hi
      · exact mem_union_right _ hi
    · rw [not_or] at h
      exact congrFun (moveOther h.1 h.2) i
  let other (G : Fin n → Fin n → E) :=
    ∑ j ∈ ((univ.erase u).erase v), charge M (cols G j)
  have eq (G : Fin n → Fin n → E) :
      total M G = other G + charge M (cols G v) + charge M (cols G u) := by
    change ∑ j, charge M (cols G j) = _
    unfold other
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨p.distinct.symm,mem_univ _⟩),sum_erase_add _ _ (mem_univ _)]
  have same : other H = other G := by
    apply sum_congr rfl
    intro j hj
    have hv := mem_erase.mp hj
    have hu := mem_erase.mp hv.2
    dsimp [cols,H]
    rw [moveOther hu.1 hv.1]
  have ph := opt.proper.afterMove p
  have h := opt.minimal H ph keep
  have cost : distance O H ≤ distance O G + 2 := moveCost opt.proper O p
  have first : total M G ≤ total M H := by
    split at h
    · exact h
    omega
  rw [eq,eq,same] at first
  change _ ≤ charge M (cols H u) + charge M (cols H v) ∧
    (charge M (cols H u) + charge M (cols H v) ≤ _ → Best M B L O H (nextLevel r))
  refine ⟨by omega,fun rev => ⟨ph,keep,fun G' pg' k' => ?_⟩⟩
  have otherLe := opt.minimal G' pg' k'
  have cnt : total M H ≤ total M G := by rw [eq,eq,same]; omega
  cases r with
  | zero => exact cnt.trans otherLe
  | succ t =>
    simp only [nextLevel,Nat.succ_ne_zero,ite_false] at otherLe ⊢
    omega

theorem Best.active (opt : Best M B L O G r) (hr : r ≤ 10) (_rk : M.eRank = n)
    (p : Path (G u) (G v) S x y) (ok : Disjoint S (L u ∪ L v))
    (dep : M.Dep (cols G u)) (free : ¬ Essential M (cols G u) x)
    (out : y ∉ M.closure (cols G u)) (ground : (↑(cols G v) : Set E) ⊆ M.E) :
    (M.Dep (cols G v) → Essential M (cols G v) y) ∧
    (M.IsBase (cols G v) → M.Indep ((cols G u).erase x) ∧
      x ∈ M.closure ((cols G v).erase y) ∧ Best M B L O (move G u v S) (nextLevel r)) := by
  have hx : x ∈ cols G u := (mem_sdiff.mp p.mem).1
  have hy : y ∈ cols G v := (mem_sdiff.mp p.symm.mem).1
  have pg := opt.proper
  have pm := pg.afterMove p
  have step := opt.compare hr p ok
  simp only [charge,pg.size,pm.size] at step
  simp only [pg.moveFirst p,pg.moveSecond p] at step
  have inc := rankInsert (A := (cols G u).erase x) (ground hy)
    (fun h => out (M.closure_subset_closure (coe_subset.mpr (erase_subset _ _)) h))
  have keep := rankErase hx free
  have low := rankSwapLower (M := M) hy x
  have bad : rank M (cols G u) ≠ n := fun h => dep.not_indep
    (rank_indep.mp (h.trans (pg.size _).symm))
  have a := rank_le M (cols G u)
  rw [pg.size] at a
  constructor
  · intro _
    by_contra h
    have no := rankErase hy h
    omega
  intro base
  have full := rank_indep.mpr base.indep
  rw [pg.size] at full
  have mem : x ∈ M.closure ((cols G v).erase y) := by
    by_contra no
    have := rankInsert (dep.subset_ground hx) no
    omega
  refine ⟨rank_indep.mp ?_,mem,step.2 (by omega)⟩
  rw [card_erase_of_mem hx,pg.size]
  omega

end RotaHighGirth.Growing
