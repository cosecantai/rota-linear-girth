module
public import RotaHighGirth.Moves
@[expose] public section
namespace RotaHighGirth
open Finset Matroid
variable {E : Type*} [DecidableEq E] {n : ℕ} {M : Matroid E}
variable {B : Fin n → Finset E} {G : Fin n → Fin n → E} {u v : Fin n}
variable {S : Finset (Fin n)} {x y : E}

/-- Number of column memberships gained by H relative to G. -/
def intrusion (G H : Fin n → Fin n → E) :=
  ∑ j, (cols H j \ cols G j).card

/-- A sequence of single alternating-path switches. One move consumes two units
of the budget, so budget 20 allows any sequence of at most ten moves. -/
inductive Reach : (Fin n → Fin n → E) → (Fin n → Fin n → E) → ℕ → Prop where
  | refl (G : Fin n → Fin n → E) (d : ℕ) : Reach G G d
  | step {G H : Fin n → Fin n → E} {u v : Fin n} {S : Finset (Fin n)} {x y : E} {d : ℕ}
      (p : Path (G u) (G v) S x y) (tail : Reach (move G u v S) H d) : Reach G H (d+2)

/-- No cheaper proper grid is reachable by the allowed number of switches. -/
structure Local (M : Matroid E) (B : Fin n → Finset E) (G : Fin n → Fin n → E) (d : ℕ) : Prop where
  proper : Proper B G
  bound : ∀ H, Proper B H → Reach G H d → cost M G ≤ cost M H

theorem intrusion_triangle (G H K : Fin n → Fin n → E) :
    intrusion G K ≤ intrusion G H + intrusion H K := by
  unfold intrusion
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro j _
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro x hx
  obtain ⟨hk,hg⟩ := mem_sdiff.mp hx
  by_cases h : x ∈ cols H j
  · exact mem_union_left _ (mem_sdiff.mpr ⟨h,hg⟩)
  · exact mem_union_right _ (mem_sdiff.mpr ⟨hk,h⟩)

theorem intrusion_move (pg : Proper B G) (p : Path (G u) (G v) S x y) :
    intrusion G (move G u v S) ≤ 2 := by
  let f := fun j => (cols (move G u v S) j \ cols G j).card
  have one (a b : E) (A : Finset E) : (insert b (A.erase a) \ A).card ≤ 1 := by
    apply le_trans (b := ({b} : Finset E).card) _ (by simp)
    apply card_le_card
    intro z hz
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp h1 with rfl|e
    · simp
    · exact (h2 (mem_erase.mp e).2).elim
  have a : f u ≤ 1 := by dsimp [f]; rw [pg.moveFirst p]; exact one ..
  have b : f v ≤ 1 := by dsimp [f]; rw [pg.moveSecond p]; exact one ..
  have z : ∑ j ∈ (univ.erase u).erase v, f j = 0 := by
    apply sum_eq_zero
    intro j hj
    obtain ⟨nv,hj'⟩ := mem_erase.mp hj
    simp [f,cols,moveOther (mem_erase.mp hj').1 nv]
  change ∑ j, f j ≤ 2
  rw [← sum_erase_add _ f (mem_univ u),
    ← sum_erase_add _ f (mem_erase.mpr ⟨p.distinct.symm,mem_univ _⟩),z]
  omega
variable {d : ℕ} {H : Fin n → Fin n → E}

theorem Reach.mono {e : ℕ} (h : Reach G H d) (le : d ≤ e) : Reach G H e := by
  induction h generalizing e with
  | refl => exact .refl _ _
  | step p tail ih =>
    rw [show e = e-2+2 by omega]
    exact .step p (ih (by omega))

theorem Reach.intrusion_le (h : Reach G H d) (pg : Proper B G) : intrusion G H ≤ d := by
  induction h with
  | refl => simp [intrusion]
  | @step G H u v S x y d p tail ih =>
    apply le_trans (intrusion_triangle G (move G u v S) H)
    exact (Nat.add_le_add (intrusion_move pg p) (ih (pg.afterMove p))).trans (by omega)

theorem Local.weaken {a : ℕ} (h : Local M B G d) (ha : a ≤ d) : Local M B G a :=
  ⟨h.1, fun H p z => h.2 H p (z.mono ha)⟩

theorem intrusion_self (G : Fin n → Fin n → E) : intrusion G G = 0 := by
  simp [intrusion]

theorem Local.compare (cheap : Local M B G d) (p : Path (G u) (G v) S x y) (hd : 2 ≤ d) :
    let H := move G u v S
    price M (cols G u) + price M (cols G v) ≤ price M (cols H u) + price M (cols H v) ∧
    (price M (cols H u) + price M (cols H v) ≤ price M (cols G u) + price M (cols G v) →
      Local M B H (d-2)) := by
  let H := move G u v S
  let other (G : Fin n → Fin n → E) :=
    ∑ j ∈ ((univ.erase u).erase v), price M (cols G j)
  have eq (G : Fin n → Fin n → E) :
      cost M G = other G + price M (cols G v) + price M (cols G u) := by
    change ∑ j, price M (cols G j) = _
    unfold other
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨p.distinct.symm,mem_univ _⟩),sum_erase_add _ _ (mem_univ _)]
  have same : other H = other G := by
    apply sum_congr rfl
    intro j hj
    have hv := mem_erase.mp hj
    have hu := mem_erase.mp hv.2
    dsimp [cols,H]
    rw [moveOther hu.1 hv.1]
  have ph : Proper B H := cheap.1.afterMove p
  have step : Reach G H 2 := .step p (.refl _ 0)
  have h := cheap.2 H ph (step.mono hd)
  rw [eq,eq,same] at h
  change _ ≤ price M (cols H u) + price M (cols H v) ∧
    (price M (cols H u) + price M (cols H v) ≤ _ → Local M B H (d-2))
  refine ⟨by omega,fun rev => ⟨ph,fun G' pg' within => le_trans ?_ (cheap.2 G' pg' ((Reach.step p within).mono (by omega)))⟩⟩
  rw [eq,eq,same]
  omega

theorem Local.transfer (cheap : Local M B G d) (rk : M.eRank = n)
    (p : Path (G u) (G v) S x y) (dep : M.Dep (cols G u))
    (ind : M.Indep ((cols G u).erase x)) (out : y ∉ M.closure (cols G u))
    (ground : (↑(cols G v) : Set E) ⊆ M.E) (hd : 2 ≤ d) :
    (M.Dep (cols G v) → Essential M (cols G v) y) ∧
    (M.IsBase (cols G v) → x ∈ M.closure ((cols G v).erase y) ∧
      Local M B (move G u v S) (d-2)) := by
  have hx := (mem_sdiff.mp p.mem).1
  have hy := (mem_sdiff.mp p.symm.mem).1
  have bad : ¬ M.IsBase (cols G u) := fun h => dep.not_indep h.indep
  have near : Near M (cols G u) := ⟨x,hx,ind⟩
  have good := transferGeometry cheap.1 rk p ind out (ground hy)
  have turn := cheap.compare p hd
  have step := cheap.1.moveSecond p
  simp only [step,show price M (cols G u) = 2 by simp [price,bad,near],
    show price M (cols (move G u v S) u) = 0 by simp [price,good],zero_add] at turn
  constructor
  · intro hd
    by_contra hne
    have h := noLoss hd hy hne (show x ∉ cols G v from p.left)
    omega
  intro base
  have free := base.indep.subset (coe_subset.mpr (erase_subset y (cols G v)))
  have bound := insertPrice free (show x ∉ cols G v from p.left)
  have zero : price M (cols G v) = 0 := by simp [price,base]
  refine ⟨?_,turn.2 (by omega)⟩
  by_contra fail
  have good' : M.IsBase (cols (move G u v S) v) := by
    apply baseOfSize rk ((cheap.1.afterMove p).size v)
    rw [step,coe_insert,free.insert_indep_iff_of_notMem
      (show x ∉ (↑((cols G v).erase y) : Set E) from fun h => p.left (mem_erase.mp h).2)]
    exact ⟨dep.subset_ground hx,fail⟩
  rw [step] at good'
  have t := turn.1
  simp only [price,ite_eq_left good',ite_eq_left base] at t
  omega
end RotaHighGirth
