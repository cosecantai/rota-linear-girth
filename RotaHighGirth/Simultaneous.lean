module

public import RotaHighGirth.Neighborhood

/-! The simultaneous subset assertion of Lemma 2.1. -/
@[expose] public section
namespace RotaHighGirth
open Finset

variable {E : Type*} [DecidableEq E] {n : ℕ}
variable {B : Fin n → Finset E} {G H : Fin n → Fin n → E} {u v : Fin n}

private theorem appendMove {S : Finset (Fin n)} {x y : E} {d : ℕ} (r : Reach G H d)
    (p : Path (H u) (H v) S x y) : Reach G (move H u v S) (d+2) := by
  induction r with
  | refl => exact .step p (.refl _ _)
  | step q _ ih => exact .step q (ih p)

omit [DecidableEq E] in
private theorem combine {S T : Finset (Fin n)} (h : Disjoint S T) :
    move (move G u v S) u v T = move G u v (T ∪ S) := by
  funext j i
  by_cases hi : i ∈ T
  · have off := fun j => moveOff (G := G) (u := u) (v := v) h j (show i ∈ (T : Set _) from hi)
    by_cases hu : j = u
    · simpa only [hu,move,ite_true,switch,mem_coe,ite_eq_left hi,
        ite_eq_left (mem_union_left S hi)] using off v
    by_cases hv : j = v
    · simpa only [move,ite_eq_right hu,ite_eq_left hv,switch,mem_coe,ite_eq_left hi,
        ite_eq_left (mem_union_left S hi)] using off u
    rw [moveOther hu hv,moveOther hu hv,moveOther hu hv]
  · by_cases hu : j = u
    · simp [hu,move,switch,hi]
    by_cases hv : j = v
    · simp [move,hv,show v ≠ u by omega,switch,hi]
    rw [moveOther hu hv,moveOther hu hv,moveOther hu hv]

/-- The disjoint alternating paths pair all exclusive labels bijectively.
Switching the union of any selected paths exchanges exactly their endpoints.
The resulting proper grid is reachable in one single-path move per selected pair. -/
theorem simultaneous (pg : Proper B G) (u v : Fin n) :
    ∃ (f : E → E) (P : E → Finset (Fin n)),
      (∀ a ∈ cols G u \ cols G v, Path (G u) (G v) (P a) a (f a)) ∧
      Set.InjOn f (↑(cols G u \ cols G v) : Set E) ∧
      (cols G u \ cols G v).image f = cols G v \ cols G u ∧
      (↑(cols G u \ cols G v) : Set E).PairwiseDisjoint P ∧
      ∀ X ⊆ cols G u \ cols G v,
        let W := move G u v (X.biUnion P)
        Proper B W ∧ Reach G W (2*X.card) ∧
          cols W u = (cols G u \ X) ∪ X.image f ∧ cols W v = (cols G v \ X.image f) ∪ X := by
  obtain ⟨f,P,hf,inj,dis⟩ := paths (pg.injective u) (pg.injective v)
  refine ⟨f,P,hf,inj,?_,dis,?_⟩
  · apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (hf x hx).symm.mem
    exact ((card_sdiff_comm ((pg.size v).trans (pg.size u).symm)).trans
      (card_image_of_injOn inj).symm).le
  intro X hX
  induction X using Finset.induction_on with
  | empty =>
    have eq : move G u v ∅ = G := by
      funext j i
      unfold move
      split_ifs with h h <;> simp [switch,h]
    simp only [biUnion_empty,eq,image_empty,sdiff_empty,union_empty]
    exact ⟨pg,.refl _ _,trivial,trivial⟩
  | @insert x X nx ih =>
    have sub := Subset.trans (subset_insert x X) hX
    have hx := hX (mem_insert_self ..)
    have p := hf x hx
    obtain ⟨ok,r,hu,hv⟩ := ih sub
    have avoid : Disjoint (X.biUnion P) (P x) := by
      apply (disjoint_biUnion_left _ _ _).mpr
      exact fun y hy => dis (sub hy) hx (fun e => nx (e ▸ hy))
    have ny : f x ∉ X.image f := by
      intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      exact nx (inj (sub hy) hx e ▸ hy)
    let H := move G u v (X.biUnion P)
    have q : Path (H u) (H v) (P x) x (f x) := by
      refine p.survive (moveOff avoid _) (moveOff avoid _) ?_ ?_
      · change x ∉ cols H v
        rw [show cols H v = _ from hv]
        exact fun h => (mem_union.mp h).elim (fun h => p.left (mem_sdiff.mp h).1) nx
      · change f x ∉ cols H u
        rw [show cols H u = _ from hu]
        exact fun h => (mem_union.mp h).elim (fun h => p.right (mem_sdiff.mp h).1) ny
    have out : x ∉ X.image f := by
      intro h
      obtain ⟨y,hy,e⟩ := mem_image.mp h
      exact (hf y (sub hy)).right (e.symm ▸ (mem_sdiff.mp hx).1)
    have out' : f x ∉ X := fun h => p.right (mem_sdiff.mp (sub h)).1
    dsimp only
    rw [biUnion_insert,← combine avoid,card_insert_of_notMem nx,Nat.mul_add,Nat.mul_one]
    refine ⟨ok.afterMove q,appendMove r q,?_,?_⟩
    · rw [ok.moveFirst q,hu,erase_union_distrib,erase_eq_of_notMem out,
        image_insert,sdiff_insert,union_insert]
    · rw [ok.moveSecond q,hv,erase_union_distrib,erase_eq_of_notMem out',
        image_insert,sdiff_insert,union_insert]
end RotaHighGirth
