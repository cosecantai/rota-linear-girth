module
public import RotaHighGirth.ESpreadGroup
public import RotaHighGirth.ETuple

/-! Three types of moves, each with three optional helper positions. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n b h l a H : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E} {L : Fin n → Finset (Fin n)}
  {X Y D F K U P Q S i j t r : Fin n} {Z W Z' W' : Finset (Fin n)}
  {c : Choices n}

structure Ready (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (V G : Grid n E) (X Y i : Fin n)
    (Z W Z' W' : Finset (Fin n)) : Prop where
  distinct : X ≠ Y
  allowX : X ∉ Z
  allowY : Y ∉ Z
  freeX : i ∉ L X
  freeY : i ∉ L Y
  common : i ∉ W
  skip : W ⊆ W'
  active : ∀ r ∉ W', ¬Essential M (cols G X) (G X r)
  zx : X ∈ Z'
  zy : Y ∈ Z'
  same : ∀ j ∉ Z', G j = V j
  donor : G Y = V Y
  avoid : Z ⊆ Z'
  proper : Proper B G
  keeps : Keeps L O G
  outside : G Y i ∉ cols G X

abbrev Scheme := Fin 3 × Bool × Bool × Bool

namespace Scheme

def opt (b : Bool) (P : Fin n) : Finset (Fin n) := if b then {P} else ∅

def receivers (s : Scheme) (Y : Fin n) : Choices n → Finset (Fin n)
  | (D,F,K,U,P,Q,S) =>
    if s.1 = 0 then {Y,D} ∪ opt s.2.1 P
    else (if s.1 = 1 then {Y,F,K,U} else {Y,D,F,K,U}) ∪
      opt s.2.1 P ∪ opt s.2.2.1 Q ∪ opt s.2.2.2 S

def decode (V : Grid n E) (C P : Fin n) (y : E) : E :=
  if h : ∃ x ∈ cols V C \ cols V P, (endpoint (V C) (V P) x).1 = y then h.choose else y

def origin (s : Scheme) (V : Grid n E) (X Y : Fin n) : Choices n → Fin n → Origin n E
  | (D,F,K,U,P,Q,S),l =>
    let src := if s.1=1 then X else D
    let first (f : E → E) : Origin n E :=
      if s.1=0 then ⟨Y,Y,D,f⟩ else if s.1=1 then ⟨Y,Y,F,f⟩ else ⟨D,Y,F,f⟩
    if l=X then (if s.1=1 then ⟨X,K,X,id⟩ else ⟨Y,Y,X,id⟩)
    else if l=Y then ⟨Y,Y,Y,id⟩
    else if l=D ∧ s.1≠1 then (if s.1=0 then ⟨Y,Y,D,id⟩ else ⟨D,K,D,id⟩)
    else if l=P then first (decode V Y P)
    else if l=F then first id
    else if l=K then ⟨src,F,K,id⟩
    else if l=U then ⟨src,K,U,id⟩
    else if l=Q then ⟨src,F,K,decode V F Q⟩
    else ⟨src,K,U,decode V K S⟩

end Scheme

def Executes (M : Matroid E) (B : Fin n → Finset E) (O : Grid n E)
    (L : Fin n → Finset (Fin n)) (V G : Grid n E) (X Y i : Fin n)
    (Z W : Finset (Fin n)) (b : ℕ) (c : Choices n) (s : Scheme) :=
  Nonempty (Ticket M B O L b V X Y Z W G i (s.receivers Y c) (s.origin V X Y c))

end RotaHighGirth.Growing.ESpread
