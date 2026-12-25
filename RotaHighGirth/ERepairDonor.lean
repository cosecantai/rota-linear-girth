module
public import RotaHighGirth.ERepairActive

/-! Count the proposed moves by reference columns. A proposal whose
specific cell changed is charged once to the distance of its witness.
Every remaining proposal has either a common column or a restart at
one witness. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

variable {U : Fin n → Grid n E} {W : Finset (Fin n)} {a z : ℕ}

theorem changed_le_cells (G V : Grid n E) : (changed G V).card ≤ cells G V := by
  unfold changed cells
  rw [card_filter]
  apply sum_le_sum
  intro j _
  split
  · rename_i ne
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
    exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  omega

theorem donorCount (p : Fin n → Fin n → E → Prop) (pg : Proper B V)
    (near : ∀ i ∈ I, cells V (U i) ≤ a)
    (supply : n*(W.card + Z.card + r) + I.card*(a + a*z) <
      ∑ l, ((B l).filter fun x => ∃ i ∈ I, p i l x).card) :
    (∃ Y ∉ Z, ∃ R : Finset (Fin n), r < R.card ∧
      ∀ l ∈ R, l ∉ W ∧ ∃ i ∈ I, U i Y = V Y ∧ p i l (V Y l)) ∨
    (∃ i ∈ I, ∃ Y ∉ Z, ∃ R : Finset (Fin n), z < R.card ∧
      ∀ l ∈ R, l ∉ W ∧ p i l (U i Y l)) := by
  classical
  let full (j l : Fin n) := ∃ i ∈ I, p i l (V j l)
  have byCells : (∑ l, ((B l).filter fun x => ∃ i ∈ I, p i l x).card) ≤
      ∑ j, (univ.filter (full j)).card := by
    rw [← countEdges univ univ (fun l j => full j l)]
    apply sum_le_sum
    intro l _
    apply le_trans _ (card_image_le (f:=fun j => V j l))
    apply card_le_card
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    rw [← pg.rows l] at a
    obtain ⟨j,_,rfl⟩ := mem_image.mp a
    exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,b⟩,rfl⟩
  let common (j) := univ.filter fun l => l ∉ W ∧ j ∉ Z ∧
      ∃ i ∈ I, U i j = V j ∧ p i l (V j l)
  let branch (i j) := univ.filter fun l => l ∉ W ∧ j ∉ Z ∧ V j ≠ U i j ∧ p i l (U i j l)
  let edits (i j) := univ.filter fun l => V j l ≠ U i j l
  by_contra! bad
  have cap (j) : (common j).card ≤ r := by
    by_cases miss : j ∈ Z
    · simp [common,miss]
    by_contra! h
    obtain ⟨l,hl,out⟩ := bad.1 j miss (common j) h
    obtain ⟨a,_,i,hi,e,q⟩ := (mem_filter.mp hl).2
    exact out a i hi e q
  have cap' (i) (hi : i ∈ I) (j) :
      (branch i j).card ≤ if V j ≠ U i j then z else 0 := by
    by_cases miss : j ∈ Z
    · simp [branch,miss]
    split
    · by_contra! h
      obtain ⟨l,hl,out⟩ := bad.2 i hi j miss (branch i j) h
      obtain ⟨a,_,_,q⟩ := (mem_filter.mp hl).2
      exact out a q
    rename_i h
    simp [branch,h]
  have localCost (i : Fin n) (hi : i ∈ I) :
      (∑ j, ((edits i j).card + (branch i j).card)) ≤ a + a*z := by
    rw [sum_add_distrib]
    apply Nat.add_le_add (near i hi)
    refine (sum_le_sum (s:=univ) (fun j _ => cap' i hi j)).trans ?_
    rw [← sum_filter,sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((changed_le_cells ..).trans (near i hi))
  have per (j : Fin n) (_ : j ∈ univ) :
      (univ.filter (full j)).card ≤ (W.card + (if j ∈ Z then n else 0) + r) +
        ∑ i ∈ I, ((edits i j).card + (branch i j).card) := by
    by_cases miss : j ∈ Z
    · have : (univ.filter (full j)).card ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
      rw [ite_eq_left miss];omega
    let D := I.biUnion fun i => edits i j ∪ branch i j
    have sub : univ.filter (full j) ⊆ W ∪ common j ∪ D := by
      intro l hl
      obtain ⟨i,hi,q⟩ := (mem_filter.mp hl).2
      by_cases drop : l ∈ W
      · exact mem_union_left _ (mem_union_left _ drop)
      by_cases eq : V j = U i j
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
          ⟨mem_univ _,drop,miss,i,hi,eq.symm,q⟩))
      apply mem_union_right
      refine mem_biUnion.mpr ⟨i,hi,?_⟩
      by_cases e : V j l = U i j l
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,drop,miss,eq,e ▸ q⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    apply (card_le_card sub).trans
    apply (card_union_le ..).trans
    apply Nat.add_le_add
    · have := cap j
      have := card_union_le W (common j)
      omega
    exact card_biUnion_le.trans (sum_le_sum fun _ _ => card_union_le ..)
  have upper := byCells.trans (sum_le_sum per)
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,
    sum_comm (s:=univ) (t:=I),← sum_filter,filter_mem_eq_inter,univ_inter,
    sum_const,sum_const,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,smul_eq_mul,
    smul_eq_mul] at upper
  have q := sum_le_sum localCost
  rw [sum_const,smul_eq_mul] at q
  linarith

end RotaHighGirth.Growing.ESpread
