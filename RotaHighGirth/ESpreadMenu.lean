module
public import RotaHighGirth.ERepairMoves

/-! Common helper tuples and certificates locating each original loss.
A shifted position is identified by matching a label in two columns.
For an optional path helper, decode sends the lost endpoint back to
the original starting label. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C t : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E}
  {L : Fin n → Finset (Fin n)} {u v w : Fin n} {Z S : Finset (Fin n)} {x y : E}

variable {X Y i : Fin n} {I W R : Finset (Fin n)}

structure Origin (n : ℕ) (E : Type*) where
  src : Fin n
  dst : Fin n
  label : Fin n
  decode : E → E

def Origin.Traces (p : Origin n E) (G : Grid n E) (X i : Fin n) (R W : Finset (Fin n))
    (loss : E) : Prop :=
  p.src ∈ insert X R ∧ p.dst ∈ R ∧ p.label ∈ insert X R ∧
    ∃ r, G p.src i = G p.dst r ∧ (p.label = X → r ∉ W) ∧ p.decode loss = G p.label r

structure Ticket (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (b : ℕ)
    (V : Grid n E) (X Y : Fin n) (Z W : Finset (Fin n)) (G : Grid n E) (i : Fin n)
    (R : Finset (Fin n)) (p : Fin n → Origin n E) where
  U : Grid n E
  lost : Fin n → E
  gain : Fin n → E
  cap : R.card ≤ 8
  target : X ∉ R
  clean : Disjoint R Z
  proper : Proper B U
  keeps : Keeps L O U
  cost : cells G U ≤ b
  same : ∀ j ∉ insert X R, U j = G j
  receiver : ∀ j ∈ R, G j = V j
  remove : ∀ j ∈ insert X R, lost j ∈ cols G j
  trace : ∀ j ∈ insert X R, (p j).Traces G X i R W (lost j)
  replace : ∀ j ∈ insert X R, cols U j = insert (gain j) ((cols G j).erase (lost j))
  common : ∃ r ∉ W, lost X = G X r
  incoming : gain X = V Y i
  active : ¬Essential M (cols G X) (G X i) → ¬Essential M (cols G X) (lost X)

structure Menu (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (D b : ℕ)
    (V : Grid n E) (X Y : Fin n) (I Z W : Finset (Fin n)) (G : Fin n → Grid n E) where
  T : Type
  [finite : Fintype T]
  [eq : DecidableEq T]
  live : Nonempty T
  R : T → Finset (Fin n)
  p : T → Fin n → Origin n E
  good : Fin n → Finset T
  density : ∀ i ∈ I, Fintype.card T ≤ D*(good i).card
  get : ∀ i ∈ I, ∀ t ∈ good i, Ticket M B O L b V X Y Z W (G i) i (R t) (p t)

end RotaHighGirth.Growing.ESpread
