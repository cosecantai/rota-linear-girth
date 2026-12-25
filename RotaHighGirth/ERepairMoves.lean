module
public import RotaHighGirth.GrowingOptimal

/-! Part E §5.2. Interface for operations sharing a donor and helpers.
All arrays are indexed by column and then row. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}


abbrev Grid (n : ℕ) (E : Type*) := Fin n → Fin n → E

def cells (G V : Grid n E) : ℕ := ∑ j, (univ.filter fun i => G j i ≠ V j i).card
def changed (G V : Grid n E) := univ.filter fun j => G j ≠ V j

structure Proposals (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (G₀ : Grid n E) (A C : ℕ)
    (V : Grid n E) (X Y : Fin n) (I Z W : Finset (Fin n)) (G : Fin n → Grid n E) : Prop where
  ref : Proper B V
  locks : Keeps L O V
  distinct : X ≠ Y
  nz : I.Nonempty
  allowX : X ∉ Z
  allowY : Y ∉ Z
  few : Z.card ≤ A
  variation : W.card ≤ A
  proper : ∀ i ∈ I, Proper B (G i)
  keeps : ∀ i ∈ I, Keeps L O (G i)
  near : ∀ i ∈ I, cells G₀ (G i) ≤ C
  localBound : ∀ i ∈ I, (changed V (G i)).card ≤ A
  agree : ∀ i ∈ I, ∀ j ∈ I, ∀ r ∉ W, G i X r = G j X r
  donor : ∀ i ∈ I, G i Y = V Y
  deficient : ∀ i ∈ I, rank M (cols (G i) X) < n
  common : ∀ i ∈ I, i ∉ W
  freeX : ∀ i ∈ I, i ∉ L X
  freeY : ∀ i ∈ I, i ∉ L Y
  outside : ∀ i ∈ I, V Y i ∉ M.closure (cols (G i) X)

structure Operations (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (D b : ℕ)
    (V : Grid n E) (X Y : Fin n) (I Z : Finset (Fin n)) (G : Fin n → Grid n E) where
  J : Finset (Fin n)
  R : Finset (Fin n)
  U : Fin n → Grid n E
  lost : Fin n → Fin n → E
  gain : Fin n → Fin n → E
  sub : J ⊆ I
  many : I.card ≤ D*J.card
  cap : R.card ≤ 8
  target : X ∉ R
  clean : Disjoint R Z
  proper : ∀ i ∈ J, Proper B (U i)
  keeps : ∀ i ∈ J, Keeps L O (U i)
  cost : ∀ i ∈ J, cells (G i) (U i) ≤ b
  same : ∀ i ∈ J, ∀ j ∉ insert X R, U i j = G i j
  receiver : ∀ i ∈ J, ∀ j ∈ R, G i j = V j
  remove : ∀ i ∈ J, ∀ j ∈ insert X R, lost i j ∈ cols (G i) j
  distinct : ∀ j ∈ insert X R, Set.InjOn (fun i => lost i j) ↑J
  replace : ∀ i ∈ J, ∀ j ∈ insert X R,
    cols (U i) j = insert (gain i j) ((cols (G i) j).erase (lost i j))
  common : ∀ i ∈ J, ∀ l ∈ J, lost i X ∈ cols (G l) X
  incoming : ∀ i ∈ J, gain i X = V Y i
  active : ∀ i ∈ J, ¬Essential M (cols (G i) X) (G i X i) →
    ¬Essential M (cols (G i) X) (lost i X)

def GroupMoves (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (G₀ : Grid n E) (D b A C : ℕ) : Prop :=
  ∀ V X Y I Z W G, Proposals M B O L G₀ A C V X Y I Z W G →
    Nonempty (Operations M B O L D b V X Y I Z G)

end RotaHighGirth.Growing.ESpread
