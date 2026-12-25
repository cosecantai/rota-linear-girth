module
public import RotaHighGirth.ERepairDonor

/-! Repair state, solution and budget. Distances are numbers of changed
cells, including cells whose column label set is unchanged. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

variable {U : Fin n → Grid n E} {W : Finset (Fin n)} {q : Fin n → ℕ}

theorem cells_self (G : Grid n E) : cells G G = 0 := by simp [cells]

theorem cells_symm (G V : Grid n E) : cells G V = cells V G := by
  unfold cells
  apply sum_congr rfl
  intro j _
  simp only [ne_comm]

theorem cells_triangle (G V W : Grid n E) : cells G W ≤ cells G V + cells V W := by
  unfold cells
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro i hi
  by_cases e : G j i = V j i
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,fun h => (mem_filter.mp hi).2 (e.trans h)⟩)
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)

theorem rowCost (G V : Grid n E) (j : Fin n) :
    (univ.filter fun i => G j i ≠ V j i).card ≤ cells G V :=
  single_le_sum (f:=fun j => (univ.filter fun i => G j i ≠ V j i).card)
    (fun _ _ => Nat.zero_le _) (mem_univ j)

/-- Lower rank requirements are enforced away from the forbidden set.
The returned grid leaves all forbidden columns literally unchanged. -/
structure Solves (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (q : Fin n → ℕ) (Z : Finset (Fin n))
    (G V : Grid n E) (s : ℕ) : Prop where
  proper : Proper B V
  keeps : Keeps L O V
  agrees : ∀ j ∈ Z, V j = G j
  meets : ∀ j ∉ Z, q j ≤ rank M (cols V j)
  cost : cells G V ≤ s

def Solvable (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (q : Fin n → ℕ) (Z : Finset (Fin n))
    (I : Finset (Fin n)) (U : Fin n → Grid n E) (s : ℕ) :=
  ∃ i ∈ I, ∃ V, Solves M B O L q Z (U i) V s

/-- The local switch result needed from Part E §7. b counts changed cells. -/
def ShortRepairs (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (G₀ : Grid n E) (c b A C : ℕ) : Prop :=
  ∀ G X Z, Proper B G → Keeps L O G → cells G₀ G + b ≤ C →
    X ∉ (Z : Finset (Fin n)) → Z.card ≤ A → rank M (cols G X) + 1 = n →
    c*n ≤ 2*∑ i, ((B i).filter fun x => x ∉ M.closure (cols G X)).card →
    ∃ V, Proper B V ∧ Keeps L O V ∧ (∀ j ∈ Z, V j = G j) ∧
      rank M (cols V X) = n ∧ (∀ j, rank M (cols G j) ≤ rank M (cols V j)) ∧ cells G V ≤ b

/-- Local hypotheses shared between all calls of the repair tree. -/
structure Setting (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (G₀ : Grid n E) (k c P D b A C : ℕ) : Prop where
  rk : M.eRank = n
  rows : ∀ i, M.IsBase (B i)
  hg : Girth M n k
  pos : 0 < k
  room : 2*k ≤ n
  cost : 0 < b
  ratio : 0 < D
  supply : ∀ X, ∃ F S, ExteriorSupply M B O L k P c X F S
  move : GroupMoves M B O L G₀ D b A C
  repair : ShortRepairs M B O L G₀ c b A C
  plenty : P*(2*k)+4*k ≤ c

/-- Invariant for a set of alternatives before processing one receiver. -/
structure Family (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (G₀ : Grid n E)
    (q : Fin n → ℕ) (X : Fin n) (Z I W : Finset (Fin n)) (U : Fin n → Grid n E)
    (V : Grid n E) (k h a s C : ℕ) : Prop where
  nz : I.Nonempty
  size : I.card ≤ h
  pos : 0 < h
  high : h ≤ 2*k
  cap : q X ≤ n
  free : X ∉ Z
  ref : Proper B V
  locks : Keeps L O V
  proper : ∀ i ∈ I, Proper B (U i)
  keeps : ∀ i ∈ I, Keeps L O (U i)
  near : ∀ i ∈ I, cells G₀ (U i) + s ≤ C
  close : ∀ i ∈ I, cells V (U i) ≤ a
  agree : ∀ i ∈ I, ∀ j ∈ I, ∀ r ∉ W, U i X r = U j X r
  deficit : ∀ i ∈ I, rank M (cols (U i) X) + 1 = q X
  meets : ∀ i ∈ I, ∀ j ∉ insert X Z, q j ≤ rank M (cols (U i) j)
  width : Width M I U X h
  terminal : h = 2*k → I.card = 2*k ∧ Separated M I U X

end RotaHighGirth.Growing.ESpread
