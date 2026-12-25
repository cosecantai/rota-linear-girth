module
public import RotaHighGirth.ELightResult
public import RotaHighGirth.Moves

/-! Apply one alternating-path adjustment after the provisional rotations.
The avoidance test ensures all changed path rows are unchanged by those
rotations. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b h l : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}
variable {x : E} {X Y D i : Fin n} {V : Grid n E}
variable {A C : Fin n → E} {y : E} {F K t r j U P Q S : Fin n} {a : ℕ}
variable {T : Finset (Fin n)} {W : Grid n E}

theorem Edit.trans (e : Edit L G V a) (f : Edit L V W b) : Edit L G W (a+b) :=
  ⟨fun i => (f.rows i).trans (e.rows i),fun j _ m => (f.locked j m).trans (e.locked j m),
    (cells_triangle G V W).trans (Nat.add_le_add e.cost f.cost)⟩

theorem Edit.weaken (e : Edit L G V a) (le : a ≤ b) : Edit L G V b :=
  ⟨e.rows,e.locked,e.cost.trans le⟩

theorem Edit.refl (G : Grid n E) (L : Fin n → Finset (Fin n)) (a : ℕ) : Edit L G G a :=
  ⟨fun _ => rfl,fun _ _ _ => rfl,by rw [cells_self]; exact Nat.zero_le _⟩

theorem Edit.exch (G : Grid n E) (u : i ∉ L X) (v : i ∉ L Y) :
    Edit L G (exch G X Y i) 2 :=
  ⟨exchRows G X Y i,exchKeeps (fun _ _ _ => rfl) u v,exchCost ..⟩

theorem switchEdit (G : Grid n E) (ne : Y ≠ P)
    (lock : Disjoint T (L Y ∪ L P)) :
    Edit L G (move G Y P T) (2*T.card) := by
  constructor
  · intro r
    by_cases m : r ∈ T
    · have e : (fun j => move G Y P T j r) = (fun j => exch G Y P r j r) := by
        funext j
        by_cases y : j = Y
        · subst j; simp [move,switch,m,exch]
        by_cases p : j = P
        · subst j; simp [move,switch,m,ne.symm,exch]
        simp [move,y,p,exch,Equiv.swap_apply_of_ne_of_ne y p]
      rw [e,exchRows]
    have e : (fun j => move G Y P T j r) = (fun j => G j r) := by
      funext j
      exact moveOff (disjoint_singleton_right.mpr m) j (mem_singleton_self r)
    rw [e]
  · intro j r m
    by_cases y : j = Y
    · subst j
      exact moveOff (lock.mono_right subset_union_left) Y m
    by_cases p : j = P
    · subst j
      exact moveOff (lock.mono_right subset_union_right) P m
    rw [moveOther y p]
  unfold cells
  have each j : (univ.filter fun r => G j r ≠ move G Y P T j r).card ≤
      if j ∈ ({Y,P} : Finset (Fin n)) then T.card else 0 := by
    split
    · apply card_le_card
      intro r m
      by_contra bad
      exact (mem_filter.mp m).2 (moveOff (G:=G) (u:=Y) (v:=P)
        (disjoint_singleton_right.mpr bad) j (mem_singleton_self r)).symm
    next m =>
      simp only [mem_insert,mem_singleton,not_or] at m
      simp [moveOther m.1 m.2]
  apply (sum_le_sum (s:=univ) (fun j _ => each j)).trans
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ ((card_insert_le ..).trans (by simp))

theorem switchCopies {A' C' : Fin n → E}
    (e : Set.EqOn A' A T) (d : Set.EqOn C' C T) (z : E) :
    copies (switch (↑T : Set (Fin n)) A' C') z + copies A z =
      copies (switch (↑T : Set (Fin n)) A C) z + copies A' z := by
  simp only [copies,card_filter,← sum_add_distrib]
  apply sum_congr rfl
  intro r _
  by_cases m : r ∈ T
  · simp [switch,m,e m,d m]
  simp [switch,m,add_comm]

theorem patch (test : Test G L a Y P y T) (ne : Y ≠ P)
    (m : Balance (G Y) (V Y) x y) (same : ∀ i ∉ T, V Y i = G Y i) (off : V P = G P) :
    ∃ W, Edit L V W (2*a) ∧ Adjusted (G Y) (G P) (W Y) (W P) x y ∧
      ∀ j, j ≠ Y → j ≠ P → W j = V j := by
  by_cases hy : y ∈ cols G Y
  swap
  · exact ⟨V,Edit.refl ..,⟨fun h => (hy h).elim,fun _ => ⟨m,off⟩⟩,fun _ _ _ => rfl⟩
  obtain ⟨out,sz,d⟩ := test.resolve_left (not_not.mpr hy)
  let J := trail (G Y) (G P) y
  have p := trail_path (mem_sdiff.mpr ⟨hy,out⟩)
  have e : Set.EqOn (V Y) (G Y) J :=
    fun i hi => same i (fun f => disjoint_left.mp d hi (mem_union_right _ f))
  have f : Set.EqOn (V P) (G P) J := by rw [off]; exact fun _ _ => rfl
  refine ⟨move V Y P J,(switchEdit V ne (d.mono_right subset_union_left)).weaken
    (Nat.mul_le_mul_left 2 sz),⟨fun _ => ⟨out,?_,?_⟩,fun u => (u hy).elim⟩,
    fun _ h k => moveOther h k⟩
  · intro z
    have b := path_balance p z
    have c := switchCopies e f z
    have q := m z
    simp only [move,ite_true]
    unfold J at c ⊢
    dsimp only at b
    linarith only [b,c,q]
  intro z
  have b := path_balance p.symm z
  have c := switchCopies f e z
  rw [off] at c
  simp only [move,ite_eq_right ne.symm,ite_true,off]
  unfold J at c ⊢
  dsimp only at b
  linarith only [b,c]

end RotaHighGirth.Growing.ESpread
