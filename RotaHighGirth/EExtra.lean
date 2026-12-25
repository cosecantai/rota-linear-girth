module
public import RotaHighGirth.ETest

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l a H : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
    {x : E} {X Y D F K U P Q S i j t r : Fin n} {Z W : Finset (Fin n)}
variable {m q : ℕ}


def rowDelta (G₀ G : Grid n E) (i : Fin n) := univ.filter fun j => G₀ j i ≠ G j i
def newCols (G₀ G : Grid n E) (x : E) :=
  univ.filter fun j => x ∈ cols G j ∧ x ∉ cols G₀ j

def unlucky (G₀ G : Grid n E) (m : ℕ) :=
  (univ.biUnion (cols G)).filter fun x => m < (newCols G₀ G x).card

theorem fewUnlucky (near : cells G₀ G ≤ m*q) (mp : 0 < m) :
    (unlucky G₀ G m).card ≤ q := by
  let A := unlucky G₀ G m
  have ub j (_ : j ∈ (univ : Finset (Fin n))) :
      (A.filter fun x => x ∈ cols G j ∧ x ∉ cols G₀ j).card ≤
        (univ.filter fun i => G₀ j i ≠ G j i).card := by
    apply le_trans _ (card_image_le (f := G j))
    apply card_le_card
    intro x hx
    obtain ⟨_,p,d⟩ := mem_filter.mp hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp p
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,fun e => d (mem_image.mpr ⟨i,hi,e⟩)⟩,rfl⟩
  have f := sum_le_sum (s:=A) fun x hx =>
    (show m ≤ (newCols G₀ G x).card from (mem_filter.mp hx).2.le)
  unfold newCols at f
  rw [sum_const,smul_eq_mul,countEdges,mul_comm A.card] at f
  exact le_of_mul_le_mul_left ((f.trans (sum_le_sum ub)).trans near) mp

def stained (G₀ G : Grid n E) (m : ℕ) (D : Fin n) :=
  univ.filter fun i => G D i ∈ unlucky G₀ G m

theorem fewStained (pg : Installed B G O L h) (bases : ∀ i, (B i).card = n)
    (near : cells G₀ G ≤ m*q) (mp : 0 < m) (few : q*n ≤ m*m) :
    (univ.filter fun D => m < (stained G₀ G m D).card).card ≤ m := by
  let A := univ.filter fun D => m < (stained G₀ G m D).card
  have f := sum_le_sum (s:=A) fun D hd =>
    (show m ≤ (stained G₀ G m D).card from (mem_filter.mp hd).2.le)
  have ub i (_ : i ∈ (univ : Finset (Fin n))) :
      (A.filter fun D => G D i ∈ unlucky G₀ G m).card ≤ q := by
    apply le_trans _ (fewUnlucky near mp)
    exact card_le_card_of_injOn (fun D => G D i) (fun _ u => (mem_filter.mp u).2)
      (rowOne pg.rows bases i).injOn
  unfold stained at f
  rw [sum_const,smul_eq_mul,countEdges] at f
  have e := f.trans (sum_le_sum ub)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_comm n] at e
  exact le_of_mul_le_mul_right (e.trans few) mp

def avoidRows (G₀ G : Grid n E) (m : ℕ) (D : Fin n) (i j : Fin n) (W : Finset (Fin n)) :=
  insert i (insert j (W ∪ stained G₀ G m D ∪
    univ.filter fun r => m < (rowDelta G₀ G r).card))

theorem skipBound (near : cells G₀ G ≤ m*q) (mp : 0 < m) (sm : q ≤ m)
    (clean : (stained G₀ G m D).card ≤ m) (skip : W.card ≤ m) :
    (avoidRows G₀ G m D i j W).card ≤ 3*m+2 := by
  let A := univ.filter fun r => m < (rowDelta G₀ G r).card
  have f := sum_le_sum (s:=A) fun r hr =>
    (show m ≤ (rowDelta G₀ G r).card from (mem_filter.mp hr).2.le)
  have e := f.trans (sum_le_sum_of_subset (subset_univ A))
  unfold rowDelta at e
  rw [sum_const,smul_eq_mul,mul_comm A.card,countEdges] at e
  have s := (le_of_mul_le_mul_left (e.trans near) mp).trans sm
  exact (card_insert_le ..).trans (Nat.add_le_add_right ((card_insert_le ..).trans
    (Nat.add_le_add_right ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add skip clean)) s)) _)) _)
    |>.trans (by omega)

theorem extra (init : Initial B G₀ h l h l)
    (pres : Prescriptions B O L b h)
    (last : usable B G L h D r) (ok : r ∉ avoidRows G₀ G m D i j W) :
    l ≤ (univ.filter fun U => usable B G L h U r ∧ G D r ∉ cols G U).card + b + m + m := by
  let x := G D r
  have fine : (newCols G₀ G x).card ≤ m := le_of_not_gt fun e => ok (by
    simp only [avoidRows,stained,mem_insert,mem_union,mem_filter,mem_univ,true_and]
    exact .inr (.inr (.inl (.inr (mem_filter.mpr ⟨mem_biUnion.mpr ⟨D,mem_univ _,
      mem_image.mpr ⟨r,mem_univ _,rfl⟩⟩,e⟩)))))
  have low : (rowDelta G₀ G r).card ≤ m := le_of_not_gt fun e => ok (by
    simp only [avoidRows,mem_insert,mem_union,mem_filter,mem_univ,true_and]
    exact .inr (.inr (.inr e)))
  let T := univ.filter fun U => usable B G L h U r ∧ x ∉ cols G U
  apply (init.reserve r x x last.2 last.2).trans
  apply le_trans _ (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (le_refl T.card)
    (pres.height r)) low) fine)
  apply le_trans _ ((card_union_le ..).trans (Nat.add_le_add_right
    ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _)) _))
  apply card_le_card
  intro U hu
  obtain ⟨_,miss,_,lit⟩ := mem_filter.mp hu
  by_cases z : G₀ U r = G U r
  swap
  · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,z⟩))
  by_cases v : x ∈ cols G U
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,v,miss⟩)
  apply mem_union_left
  apply mem_union_left
  by_cases d : r ∈ L U
  · exact mem_union_right _ (mem_taken.mpr d)
  rw [z] at lit
  exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,⟨d,lit⟩,v⟩)

end RotaHighGirth.Growing.ESpread
