module
public import RotaHighGirth.ERepairWeights

/-! Part E §8. Start a call at the deficiency of one chosen column.
The budget released by a successful call covers its edits. Minimize the
remaining budget to finish all the columns without leaving the radius
on which the helper operations and local repairs apply. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

open Budget

theorem deficiency (p : Setting M B O L G₀ k c P D b A C)
    (pg : Proper B G) (X) : n - rank M (cols G X) ≤ k := by
  by_contra! bad
  obtain ⟨F,sub,eq⟩ := exists_subset_card_eq
    (show n-k ≤ (cols G X).card by rw [pg.size];omega)
  have ind := smallIndep p.hg ((coe_subset.mpr sub).trans (pg.ground p.rows _)) eq.le
  have le : rank M F ≤ rank M (cols G X) := by
    apply ENat.natCast_le_natCast.mp
    rw [rankCast,rankCast]
    exact M.eRk_mono (coe_subset.mpr sub)
  rw [rank_indep.mpr ind,eq] at le
  omega

theorem repairOne (p : Setting M B O L G₀ k c P D b A C)
    (pg : Proper B G) (holds : Keeps L O G) (i : ℕ) (gap : n - rank M (cols G X) = i+1)
    (near : cells G₀ G + b*Budget.price k i ≤ C)
    (margin : 10^12*b*D*k ≤ n) (allow : 10^9*b*k ≤ A) (supply : 10^6*(D+b) ≤ P) :
    ∃ V, Proper B V ∧ Keeps L O V ∧ cells G V ≤ b*Budget.price k i ∧
      rank M (cols G X) < rank M (cols V X) ∧
      ∀ j, rank M (cols G j) ≤ rank M (cols V j) := by
  have le := deficiency p pg X
  have kp := p.pos
  have bound : i+1 ≤ 2*k := by omega
  obtain ⟨ok,hi⟩ := levelValid bound
  have rule := repairLevel p margin allow supply _ ok _ (Nat.succ_pos _) bound
    (enoughLevel _ _) hi
  let q := fun j => rank M (cols G j) + if j = X then 1 else 0
  have top : q X = rank M (cols G X) + 1 := by simp [q]
  have fam : Family M B O L G₀ q X ∅ {X} ∅ (fun _ => G) G k (i+1)
      (9*b*Budget.price k i) (b*Budget.price k i) C := by
    refine ⟨singleton_nonempty _,by simp,by omega,bound,by omega,by simp,pg,holds,
      fun _ _ => pg,fun _ _ => holds,fun _ _ => near,fun _ _ => by simp [cells_self],
      fun _ _ _ _ _ _ => rfl,fun _ _ => top.symm,?_,?_,fun h => by omega⟩
    · intro _ _ j hj
      have ne : j ≠ X := by simpa using hj
      simp [q,ne]
    intro J sub
    have h : rank M J ≤ rank M (cols G X) := by
      apply ENat.natCast_le_natCast.mp
      rw [rankCast,rankCast,← M.eRk_closure_eq (↑(cols G X) : Set E)]
      exact M.eRk_mono (sub X (mem_singleton_self _))
    omega
  obtain ⟨_,_,V,sol⟩ := rule _ _ _ _ _ _ _ fam (by simp) (by simp)
  have h := sol.meets X (notMem_empty _)
  refine ⟨V,sol.proper,sol.keeps,sol.cost,by omega,?_⟩
  exact fun j => (Nat.le_add_right _ _).trans (sol.meets j (notMem_empty _))

def fuel (M : Matroid E) (k : ℕ) (G : Grid n E) :=
  ∑ j, remaining k (n - rank M (cols G j))

theorem repairAll (p : Setting M B O L G₀ k c P D b A C)
    (pg : Proper B G) (holds : Keeps L O G)
    (near : cells G₀ G + 1000000*b*n*k ≤ C)
    (margin : 10^12*b*D*k ≤ n) (allow : 10^9*b*k ≤ A) (supply : 10^6*(D+b) ≤ P) :
    Full M B := by
  let validGrid := fun r => ∃ V, Proper B V ∧ Keeps L O V ∧
    cells G₀ V + b*fuel M k V ≤ C ∧ fuel M k V = r
  have existsGrid : ∃ r, validGrid r := by
    have h : fuel M k G ≤ n*(1000000*k) := by
      have sum := sum_le_sum (s:=univ) (fun j _ =>
        (remainingMono k (deficiency p pg j)).trans (allPrices k))
      rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at sum
      exact sum
    exact ⟨_,G,pg,holds,(Nat.add_le_add_left (Nat.mul_le_mul_left b h) _).trans
      (by linarith),rfl⟩
  obtain ⟨V,proper,fixed,room,minimal⟩ := Nat.find_spec existsGrid
  refine ⟨V,proper,?_⟩
  intro X
  apply baseOfSize p.rk (proper.size X)
  by_contra bad
  have ne : rank M (cols V X) ≠ n := fun h =>
    bad (rank_indep.mp (h.trans (proper.size X).symm))
  have top := rankCap p.rk (cols V X)
  obtain ⟨i,gap⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n - rank M (cols V X) ≠ 0)
  let rest := fun W : Grid n E =>
    ∑ j ∈ univ.erase X, remaining k (n - rank M (cols W j))
  have eq (W : Grid n E) : fuel M k W = rest W + remaining k (n - rank M (cols W X)) :=
    (sum_erase_add _ _ (mem_univ _)).symm
  have budget : fuel M k V = rest V + (remaining k i + Budget.price k i) := by
    rw [eq,gap,remaining,sum_range_succ];rfl
  have inside : cells G₀ V + b*Budget.price k i ≤ C :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left b (by omega : Budget.price k i ≤ fuel M k V)) _).trans room
  obtain ⟨W,w,l,cost,up,keep⟩ := repairOne p proper fixed i gap inside margin allow supply
  have lower : rest W ≤ rest V :=
    sum_le_sum fun j _ => remainingMono k (Nat.sub_le_sub_left (keep j) _)
  have spent : fuel M k W + Budget.price k i ≤ fuel M k V := by
    have := remainingMono k (by omega : n - rank M (cols W X) ≤ i)
    rw [eq W]
    omega
  have decreased : fuel M k W < Nat.find existsGrid := by
    have positive : 0 < Budget.price k i := by unfold Budget.price T; positivity
    omega
  apply Nat.find_min existsGrid decreased
  refine ⟨W,w,l,?_,rfl⟩
  have le := Nat.mul_le_mul_left b spent
  rw [mul_add] at le
  have := cells_triangle G₀ V W
  omega

end RotaHighGirth.Growing.ESpread
