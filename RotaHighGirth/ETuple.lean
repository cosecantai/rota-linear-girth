module
public import RotaHighGirth.ELightPaths

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l a H : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
    {x : E} {X Y D F K U P Q S i j t r : Fin n} {Z W : Finset (Fin n)}

abbrev Choices (n : ℕ) := Fin n × Fin n × Fin n × Fin n × Fin n × Fin n × Fin n
structure Chain (B : Fin n → Finset E) (G : Grid n E)
    (L : Fin n → Finset (Fin n)) (a h : ℕ) (Z W : Finset (Fin n))
    (x : E) (i j R Y D F K U P Q S t r : Fin n) : Prop where
  relay : Relay B G L h x j R D F K t r
  ti : t ≠ i
  ri : r ≠ i
  allowed : r ∉ W
  f : F ∉ Z
  k : K ∉ Z
  u : U ∉ insert F (insert K Z)
  p : P ∉ insert U (insert F (insert K Z))
  q : Q ∉ insert P (insert U (insert F (insert K Z)))
  s : S ∉ insert Q (insert P (insert U (insert F (insert K Z))))
  last : usable B G L h U r
  absent : G D r ∉ cols G U
  firstTest : Test G L a Y P (G F j) {i,j}
  midTest : Test G L a F Q (G K t) {j,t}
  lastTest : Test G L a K S (G U r) {t,r}

def Suitable (B : Fin n → Finset E) (G : Grid n E)
    (L : Fin n → Finset (Fin n)) (a h : ℕ) (Z W : Finset (Fin n))
    (X Y i : Fin n) : Choices n → Prop
  | (D,F,K,U,P,Q,S) =>
    (¬light B h (G X i) ∧ ∃ t r, Chain B G L a h Z W (G X i) i i X Y X F K U P Q S t r) ∨
    (light B h (G X i) ∧ D ∉ Z ∧ i ∉ L D ∧ G X i ∉ cols G D ∧
      ((P ∉ insert D Z ∧ (G D i ∉ cols G Y ∨ light B h (G D i)) ∧
        Test G L a Y P (G D i) {i}) ∨
       (¬light B h (G D i) ∧ ∃ j t r, j ≠ i ∧ j ∉ L Y ∧ G Y j = G D i ∧
        Chain B G L a h (insert D Z) W (G D i) i j Y Y D F K U P Q S t r)))

end RotaHighGirth.Growing.ESpread
