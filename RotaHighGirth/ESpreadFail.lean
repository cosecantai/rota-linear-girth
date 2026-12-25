module
public import RotaHighGirth.ERepairContract
public import RotaHighGirth.GrowingSwitch

/-! Transfer the obstruction to a short repair along one active path. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C t : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E}
  {L : Fin n → Finset (Fin n)} {u v w : Fin n} {Z S : Finset (Fin n)} {x y : E}

theorem moveCells (G : Grid n E) (u v : Fin n) (S : Finset (Fin n)) :
    cells G (move G u v S) ≤ 2*S.card := by
  let H := move G u v S
  let d (j) := (univ.filter fun i => G j i ≠ H j i).card
  calc
    _ = ∑ j ∈ ({u,v} : Finset (Fin n)), d j := by
      symm
      apply sum_subset (subset_univ _)
      intro j _ hj
      simp at hj
      simp [d,H,moveOther hj.1 hj.2]
    _ ≤ ∑ _j ∈ ({u,v} : Finset (Fin n)), S.card := by
      apply sum_le_sum
      intro j _
      apply card_le_card
      intro i hi
      by_contra no
      exact (mem_filter.mp hi).2 (moveOff (disjoint_singleton_right.mpr no) j (mem_singleton_self i)).symm
    _ ≤ _ := by
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_insert_le .. |>.trans (by simp))

structure Fail (M : Matroid E) (B : Fin n → Finset E) (L : Fin n → Finset (Fin n))
    (O G : Grid n E) (Z : Finset (Fin n)) (u : Fin n) (t r : ℕ) : Prop where
  proper : Proper B G
  keep : Keeps L O G
  free : u ∉ Z
  defect : rank M (cols G u) + 1 = n
  no : ∀ V, Proper B V → Keeps L O V → (∀ j ∈ Z, V j = G j) →
    rank M (cols V u) = n → (∀ j, rank M (cols G j) ≤ rank M (cols V j)) →
    cells G V ≤ (11-r)*(2*t) → False

theorem Fail.active (opt : Fail M B L O G Z u t r) (hr : r ≤ 10) (_rk : M.eRank = n)
    (p : Path (G u) (G v) S x y) (ok : Disjoint S (L u ∪ L v))
    (av : v ∉ Z) (len : S.card ≤ t)
    (dep : M.Dep (cols G u)) (free : ¬ Essential M (cols G u) x)
    (out : y ∉ M.closure (cols G u)) (ground : (↑(cols G v) : Set E) ⊆ M.E) :
    (M.Dep (cols G v) → Essential M (cols G v) y) ∧
    (M.IsBase (cols G v) → M.Indep ((cols G u).erase x) ∧
      x ∈ M.closure ((cols G v).erase y) ∧ Fail M B L O (move G u v S) Z v t (r+1)) := by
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
  have pg := opt.proper
  have pm : Proper B H := pg.afterMove p
  have hx : x ∈ cols G u := (mem_sdiff.mp p.mem).1
  have hy : y ∈ cols G v := (mem_sdiff.mp p.symm.mem).1
  have same (j) (hj : j ∈ Z) : H j = G j :=
    moveOther (fun e => opt.free (e ▸ hj)) (fun e => av (e ▸ hj))
  have old := opt.defect
  have high : rank M (cols H u) = n := by
    rw [show cols H u = _ from pg.moveFirst p,rankInsert (ground hy)
      (fun h => out (M.closure_subset_closure (coe_subset.mpr (erase_subset _ _)) h)),rankErase hx free,old]
  have others (j) (hj : j ≠ v) : rank M (cols G j) ≤ rank M (cols H j) := by
    by_cases ju : j=u
    · subst j; omega
    rw [cols,cols,show H j=G j from moveOther ju hj]
  have cost : cells G H ≤ 2*t := (moveCells ..).trans (by omega)
  have loss : rank M (cols H v) < rank M (cols G v) := by
    by_contra! good
    apply opt.no H pm keep same high
    · intro j; by_cases e : j=v
      · exact e.symm ▸ good
      exact others _ e
    exact cost.trans (by simpa using Nat.mul_le_mul_right (2*t) (by omega : 1 ≤ 11-r))
  rw [show cols H v = _ from pg.moveSecond p] at loss
  have low := rankSwapLower (M := M) hy x
  constructor
  · intro _
    by_contra h
    have := rankErase hy h
    omega
  intro base
  have full := rank_indep.mpr base.indep
  rw [pg.size] at full
  have mem : x ∈ M.closure ((cols G v).erase y) := by
    by_contra no
    have := rankInsert (dep.subset_ground hx) no
    omega
  refine ⟨rank_indep.mp ?_,mem,pm,keep,av,?_,?_⟩
  · rw [card_erase_of_mem hx,pg.size,rankErase hx free]
    omega
  · rw [pg.moveSecond p]; omega
  intro V pv kv agree top meets budget
  apply opt.no V pv kv (fun j hj => (agree j hj).trans (same j hj))
  · have z := meets u
    have ub := rank_le M (cols V u)
    rw [pv.size] at ub
    change rank M (cols H u) ≤ _ at z
    omega
  · intro j; by_cases e : j=v
    · subst j; exact full.trans_le top.ge
    exact (others j e).trans (meets j)
  apply (cells_triangle _ H _).trans
  have eq : 11-r = 1 + (11-(r+1)) := by omega
  rw [eq,add_mul,one_mul]
  exact Nat.add_le_add cost budget

end RotaHighGirth.Growing.ESpread
