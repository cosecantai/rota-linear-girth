module
public import RotaHighGirth.ELightBalance
public import RotaHighGirth.ETuple

/-! Postconditions of the elementary operations, before collecting
simultaneous proposals. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}
variable {A C : Fin n → E} {y : E} {F K t r j U P Q S : Fin n} {a : ℕ}
variable {Z W : Finset (Fin n)} {R : Fin n}

structure Edit (L : Fin n → Finset (Fin n)) (G V : Grid n E) (a : ℕ) : Prop where
  rows : ∀ i, univ.image (fun j => V j i) = univ.image (fun j => G j i)
  locked : Keeps L G V
  cost : cells G V ≤ a

structure Adjusted (A C A' C' : Fin n → E) (x y : E) : Prop where
  used : y ∈ labels A → y ∉ labels C ∧ Balance A A' x (endpoint A C y).1 ∧
    Balance C C' (endpoint A C y).1 y
  unused : y ∉ labels A → Balance A A' x y ∧ C' = C

structure DirectResult (L : Fin n → Finset (Fin n)) (G V : Grid n E) (a : ℕ)
    (X Y D P i : Fin n) : Prop where
  edit : Edit L G V (12+6*a)
  off : ∀ j ∉ ({X,Y,D,P} : Finset (Fin n)), V j = G j
  target : X ≠ Y → Balance (G X) (V X) (G X i) (G Y i)
  donor : Adjusted (G Y) (G P) (V Y) (V P) (G Y i) (G D i)
  endCol : Balance (G D) (V D) (G D i) (G X i)

structure ChainResult (L : Fin n → Finset (Fin n)) (G V : Grid n E) (a : ℕ)
    (X Y D F K U P Q S i j t r : Fin n) : Prop where
  edit : Edit L G V (12+6*a)
  off : ∀ c ∉ ({X,Y,D,F,K,U,P,Q,S} : Finset (Fin n)), V c = G c
  target : X ≠ Y → D ≠ X → Balance (G X) (V X) (G X i) (G Y i)
  donor : Adjusted (G Y) (G P) (V Y) (V P) (G Y i) (G F j)
  first : Adjusted (G F) (G Q) (V F) (V Q) (G F j) (G K t)
  middle : Adjusted (G K) (G S) (V K) (V S) (G K t) (G U r)
  last : Balance (G U) (V U) (G U r) (G D r)
  endCol : Balance (G D) (V D) (G D r) (if D = X then G Y i else G X i)

theorem Balance.replacement (m : Balance A C x y) (inj : Function.Injective A)
    (old : x ∈ labels A) (fresh : y ∉ labels A) : labels C = insert y ((labels A).erase x) := by
  ext z
  simp only [mem_insert,mem_erase,← copies_pos]
  have one : copies A z ≤ 1 := (copies_le ..).mpr fun i j u v => inj (u.trans v.symm)
  have e := m z
  by_cases zy : z = y
  · subst z
    have f : 0 = copies A y := Nat.eq_zero_of_not_pos (mt (copies_pos A y).mp fresh) |>.symm
    have d : x ≠ y := fun e => fresh (e ▸ old)
    simp [unit,d] at e
    simp
    omega
  by_cases zx : z = x
  · subst z
    simp [unit,Ne.symm zy] at e
    simp [zy]
    omega
  simp [unit,Ne.symm zx,Ne.symm zy] at e
  simp [zy,zx,e]

theorem Balance.injective (m : Balance A C x y) (inj : Function.Injective A)
    (fresh : y ∉ labels A) : Function.Injective C := by
  intro i j e
  have one : copies A (C j) ≤ 1 :=
    (copies_le ..).mpr fun i j u v => inj (u.trans v.symm)
  apply (copies_le C (C j)).mp _ i j e rfl
  have eq := m (C j)
  by_cases h : y = C j
  · have absent : ¬0 < copies A (C j) := mt (copies_pos ..).mp (h ▸ fresh)
    rw [show unit y (C j) = 1 by simp [unit,h]] at eq
    omega
  rw [show unit y (C j) = 0 by simp [unit,h]] at eq
  omega

end RotaHighGirth.Growing.ESpread
