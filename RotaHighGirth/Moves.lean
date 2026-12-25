module

public import RotaHighGirth.Paths

@[expose] public section
namespace RotaHighGirth
open Finset Matroid
open scoped Classical

variable {E : Type*} [DecidableEq E] {n : ℕ} {M : Matroid E}
variable {B : Fin n → Finset E} {G : Fin n → Fin n → E} {u v : Fin n}
variable {S : Finset (Fin n)} {x y : E}

/-- One alternating-path move on the actual grid. -/
def move (G : Fin n → Fin n → E) (u v : Fin n) (S : Finset (Fin n)) (j : Fin n) :=
  if j = u then switch (↑S) (G u) (G v) else
  if j = v then switch (↑S) (G v) (G u) else G j

omit [DecidableEq E] in
theorem moveOther {j : Fin n} (hu : j ≠ u) (hv : j ≠ v) :
    move G u v S j = G j := by simp [move,hu,hv]

omit [DecidableEq E] in
theorem moveOff {T : Finset (Fin n)} (h : Disjoint S T) (j : Fin n) :
    Set.EqOn (move G u v S j) (G j) T := by
  intro r hr
  have nh := disjoint_left.mp h.symm hr
  by_cases h1 : j = u
  · simp [move,h1,switch,nh]
  by_cases h2 : j = v
  · subst j; simp [move,h1,switch,nh]
  · rw [moveOther h1 h2]

theorem Path.distinct (p : Path (G u) (G v) S x y) : u ≠ v := by
  rintro rfl
  exact p.left (mem_sdiff.mp p.mem).1

theorem Proper.moveFirst (pg : Proper B G) (p : Path (G u) (G v) S x y) :
    cols (move G u v S) u = insert y ((cols G u).erase x) := by
  simp only [cols,move,ite_true]
  exact p.switched (pg.injective u)

theorem Proper.moveSecond (pg : Proper B G) (p : Path (G u) (G v) S x y) :
    cols (move G u v S) v = insert x ((cols G v).erase y) := by
  simp only [cols,move,ite_eq_right p.distinct.symm,ite_true]
  exact p.symm.switched (pg.injective v)

theorem Proper.afterMove (pg : Proper B G) (p : Path (G u) (G v) S x y) :
    Proper B (move G u v S) := by
  have ne := p.distinct
  constructor
  · intro j
    by_cases hj : j = u
    · subst j; simpa only [move,ite_true] using p.injective (pg.injective u)
    by_cases hv : j = v
    · subst j; simpa only [move,ite_true,ite_eq_right ne.symm] using p.symm.injective (pg.injective v)
    rw [moveOther hj hv]
    exact pg.injective j
  · intro i
    rw [← pg.rows i]
    ext a
    simp only [mem_image,mem_univ,true_and]
    by_cases h : i ∈ S
    · constructor
      · rintro ⟨j,rfl⟩
        by_cases hj : j = u
        · exact ⟨v,by simp [move,hj,switch,h]⟩
        by_cases hv : j = v
        · exact ⟨u,by simp [move,hv,switch,h,ne.symm]⟩
        exact ⟨j,by rw [moveOther hj hv]⟩
      · rintro ⟨j,rfl⟩
        by_cases hj : j = u
        · exact ⟨v,by simp [move,hj,switch,h,ne.symm]⟩
        by_cases hv : j = v
        · exact ⟨u,by simp [move,hv,switch,h]⟩
        exact ⟨j,by rw [moveOther hj hv]⟩
    · have eq (j : Fin n) : move G u v S j i = G j i := by
        unfold move
        split_ifs <;> simp_all only [switch,mem_coe,ite_false]
      simp only [eq]

variable {A : Finset E}

theorem Near.delete (near : Near M A) (hx : x ∈ A) (free : ¬ Essential M A x) :
    M.Indep (A.erase x) := by
  obtain ⟨y,hy,ind⟩ := near
  have hcl : x ∈ M.closure (A.erase x) := by
    by_contra bad
    exact free ⟨hx,bad⟩
  have eq := closure_insert_eq_of_mem_closure hcl
  rw [← coe_insert,insert_erase hx] at eq
  have h := congrArg M.eRk eq
  rw [M.eRk_closure_eq,M.eRk_closure_eq] at h
  apply (indep_iff_eRk_eq_encard_of_finite (finite_toSet _)).mpr
  apply (M.eRk_le_encard _).antisymm
  rw [← h,Set.encard_coe_eq_coe_finsetCard,card_erase_of_mem hx,
    ← card_erase_of_mem hy,← Set.encard_coe_eq_coe_finsetCard,← ind.eRk_eq_encard]
  exact M.eRk_mono (coe_subset.mpr (erase_subset _ _))

theorem insertPrice (ind : M.Indep (A.erase x)) (hy : y ∉ A) :
    price M (insert y (A.erase x)) ≤ 2 := by
  have near : Near M (insert y (A.erase x)) := ⟨y,mem_insert_self ..,by
    rw [erase_insert (show y ∉ A.erase x by simp [hy])]; exact ind⟩
  simp only [price,ite_eq_left near]
  split <;> omega

theorem noLoss (dep : M.Dep A) (hx : x ∈ A) (free : ¬ Essential M A x) (hy : y ∉ A) :
    price M (insert y (A.erase x)) ≤ price M A := by
  have bad : ¬ M.IsBase A := fun base => dep.not_indep base.indep
  by_cases h : Near M A
  · exact (insertPrice (h.delete hx free) hy).trans (by simp [price,bad,h])
  simp only [price,ite_eq_right bad,ite_eq_right h]
  split_ifs <;> omega

theorem transferGeometry (pg : Proper B G) (rk : M.eRank = n)
    (p : Path (G u) (G v) S x y) (ind : M.Indep ((cols G u).erase x))
    (out : y ∉ M.closure (cols G u)) (ground : y ∈ M.E) :
    M.IsBase (cols (move G u v S) u) := by
  apply baseOfSize rk ((pg.afterMove p).size u)
  rw [pg.moveFirst p,coe_insert,ind.insert_indep_iff_of_notMem
    (show y ∉ (↑((cols G u).erase x) : Set E) from fun h => p.right (mem_erase.mp h).2)]
  exact ⟨ground,fun h => out (M.closure_subset_closure (coe_subset.mpr (erase_subset _ _)) h)⟩

end RotaHighGirth
