module
public import RotaHighGirth.LossRefresh

/-! One integer potential charges for deficits, spent clearance and columns that have participated in a reshuffle. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}
variable {b L : ℕ} {U : Finset E}
  {A C F Y R : Fin n → Finset E} {row : E → Fin n}
  {x y : E} {S : Finset (Fin n)}

variable {O D : Fin n → Fin n → E} {a : ℝ} {i : Fin n}
variable {Q V : Finset (Fin n)} {K : Set E}
variable {Z : Fin n → Fin n → E} {c d : Fin n → ℕ}

def lack (M : Matroid E) (B P : Fin n → Finset E) (O : Fin n → Fin n → E) (j : Fin n) :=
  n - rank M (whole B P O j)

def gridScore (M : Matroid E) (B P : Fin n → Finset E) (O : Fin n → Fin n → E)
    (b L : ℕ) (V : Finset (Fin n)) (c : Fin n → ℕ) :=
  300*(L+5)*(∑ j, lack M B P O j) + 100*(∑ j, c j) + 2*b*V.card

structure State (M : Matroid E) (B P : Fin n → Finset E) (k b : ℕ)
    (D O : Fin n → Fin n → E) (V : Finset (Fin n)) (c : Fin n → ℕ) : Prop where
  fill : Filled B P O
  clear : ∀ j, control M B P (whole B P O) b j (c j)
  safe : ∀ j, 4*c j + 8*lack M B P O j ≤ b + 8 + 8*k
  old : ∀ j ∉ V, (whole B P D j \ whole B P O j).card ≤ c j

theorem Scale.cheap (q : Scale n k b L) : 200*(L+5)*k ≤ b := by
  linarith [q.slack,Nat.zero_le (L*k)]

theorem State.ok (u : State M B P k b D O V c) (q : Scale n k b L) (j) :
    c j < b := by
  have := u.safe j
  have := q.cost
  have := q.pos
  omega

theorem Filled.lackBound (f : Filled B P O) (h : Frozen M B P k a)
    (r : Owner B row) (law : Law M (univ.biUnion B) n k) (j) :
    lack M B P O j ≤ k := by
  have g := f.arena h r law
  have le := law.nullity (g.sub j) (g.size j).le
  rw [g.size] at le
  unfold lack
  omega

theorem startState (h : Frozen M B P k a) (bounds : Bounds n k a (block a))
    (r : Owner B row) (law : Law M (univ.biUnion B) n k)
    (initial : Filled B P D) (clear : Clear M B P D a (block a)) :
    State M B P k (block a) D D ∅ (fun _ => 0) := by
  refine ⟨initial,fun j => startControl initial r (zero_le_one.trans (bounds.log.trans bounds.big))
    j (clear j),?_,by simp⟩
  intro j
  have := initial.lackBound h r law j
  omega

theorem startScore (h : Frozen M B P k a) (q : Scale n k b L)
    (r : Owner B row) (law : Law M (univ.biUnion B) n k) (initial : Filled B P D) :
    2*gridScore M B P D b L ∅ (fun _ => 0) ≤ 3*b*n := by
  have ub := sum_le_sum (s:=univ) (fun j _ => initial.lackBound h r law j)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at ub
  simp only [gridScore,sum_const_zero,mul_zero,card_empty,add_zero]
  linarith [Nat.mul_le_mul_left (600*(L+5)) ub,Nat.mul_le_mul_right n q.cheap]

theorem freshSupply (q : Scale n k b L) (small : 2*gridScore M B P O b L V c ≤ 3*b*n)
    (count : Q.card = b) : 22*n ≤ 100*(V ∪ Q)ᶜ.card := by
  have bp := q.pos
  have bc := q.cost
  have cap : 4*V.card ≤ 3*n := by
    apply le_of_mul_le_mul_left _ (show 0 < b by omega)
    unfold gridScore at small
    linarith [Nat.zero_le (300*(L+5)*(∑ j, lack M B P O j)),Nat.zero_le (∑ j, c j)]
  have u := card_union_le V Q
  rw [card_compl,Fintype.card_fin]
  have := q.small
  omega

theorem refreshScore (q : Scale n k b L) (size : Q.card = 5*b)
    (saved : b*b + 4*(∑ j, d j) ≤ 4*(∑ j, c j))
    (loss : (∑ j, lack M B P Z j) ≤ (∑ j, lack M B P O j) + Q.card*k) :
    gridScore M B P Z b L (V ∪ Q) d < gridScore M B P O b L V c := by
  have cst := Nat.mul_le_mul_left (300*(L+5)) loss
  have updates := Nat.mul_le_mul_left (2*b) (card_union_le V Q)
  rw [size] at cst updates
  have pos : 0 < b := by have := q.pos; have := q.cost; omega
  unfold gridScore
  linarith [Nat.mul_le_mul_left b q.cheap,Nat.mul_pos pos pos]

theorem advanceScore (extra : (∑ j, d j) ≤ (∑ j, c j) + (L+5)*2)
    (gain : (∑ j, lack M B P Z j) + 1 ≤ (∑ j, lack M B P O j)) :
    gridScore M B P Z b L V d < gridScore M B P O b L V c := by
  unfold gridScore
  linarith [Nat.mul_le_mul_left (300*(L+5)) gain,Nat.zero_le L]

end RotaHighGirth.Growing.Loss
