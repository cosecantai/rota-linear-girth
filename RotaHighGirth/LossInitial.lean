module
public import RotaHighGirth.LossDense

/-! Pass from the initial projected grid to independent occurrence sets. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

structure Data (M : Matroid E) (B : Fin n → Finset E) (k : ℕ) (t : ℝ) : Prop where
  rk : M.eRank = n
  rows : ∀ i, M.IsBase (B i)
  sep : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  loss : ∀ A ⊆ univ.biUnion B, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A
  pos : 1 ≤ k
  large : 10^6*k^2 ≤ n
  ht : 0 < t
  tiny : 100*t ≤ 1
  slow : 100*t*k ≤ Real.log n

theorem Data.width (d : Data M B k t) : 1000000*k ≤ n := by
  have := d.large
  nlinarith [d.pos]

theorem Data.size (d : Data M B k t) (i) : (B i).card = n := baseSize d.rk (d.rows i)

theorem Data.total (d : Data M B k t) : (univ.biUnion B).card = n*n := by
  rw [card_biUnion (fun i _ j _ h => d.sep i j h)]
  simp [d.size]

theorem Data.ground (d : Data M B k t) : (↑(univ.biUnion B) : Set E) ⊆ M.E := by
  intro x hx
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
  exact (d.rows i).subset_ground hi

theorem Data.omitCount (d : Data M B k t) (H : Set E) :
    (misses (univ.biUnion B) H).card = ∑ i, away (B i) H := by
  have e : misses (univ.biUnion B) H = univ.biUnion (fun i => misses (B i) H) := by
    ext x
    simp [misses,exists_and_right]
  rw [e,card_biUnion (t := fun i => misses (B i) H) (fun i _ j _ h =>
    (d.sep i j h).mono (filter_subset _ _) (filter_subset _ _))]
  rfl

def Tight (M : Matroid E) (B : Fin n → Finset E) (k : ℕ) (S : Finset E) :=
  ∀ H : Set E, M.closure H = H → (↑S : Set E) ⊆ H → ¬ M.E ⊆ H →
    n*n < 4*(k+1)*(misses (univ.biUnion B) H).card

structure Board (M : Matroid E) (B : Fin n → Finset E) (k : ℕ)
    (P : Fin n → Finset E) : Prop where
  sub : ∀ j, P j ⊆ univ.biUnion B
  ind : ∀ j, M.Indep (P j)
  sep : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  single : ∀ j i, (P j ∩ B i).card ≤ 1
  cap : ∀ j, (P j).card ≤ 3*k
  light : ∀ i, 100*(univ.biUnion P ∩ B i).card ≤ n+100
  tight : ∀ j, Tight M B k (P j)

theorem Data.start (d : Data M B k t) :
    ∃ P, Board M B k P ∧ ∀ j, (P j).card ≤ k := by
  have w := d.width
  obtain ⟨O,L,perm,card,loads,_,hit⟩ :=
    lossReservation d.rk d.rows d.sep d.loss d.pos (by omega)
  let Q (j : Fin n) := (L j).image (O j)
  have home (j i) : O j i ∈ B i := by rw [← perm]; exact mem_image_of_mem _ (mem_univ j)
  have locate (j i) (x) (hx : x ∈ Q j) (hi : x ∈ B i) : i ∈ L j ∧ O j i = x := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    have eq : i = u := by
      by_contra ne
      exact disjoint_left.mp (d.sep i u ne) hi (home j u)
    subst u
    exact ⟨hu,rfl⟩
  have sub (j) : Q j ⊆ univ.biUnion B := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    exact mem_biUnion.mpr ⟨u,mem_univ _,home j u⟩
  have chooseBasis (j) : ∃ S ⊆ Q j, M.Indep S ∧ M.closure (Q j) = M.closure S := by
    obtain ⟨I,hI⟩ := M.exists_isBasis (Q j) ((coe_subset.mpr (sub j)).trans d.ground)
    have finite := (Q j).finite_toSet.subset hI.subset
    refine ⟨finite.toFinset,?_,?_,?_⟩
    · exact fun x hx => hI.subset (finite.mem_toFinset.mp hx)
    · rw [finite.coe_toFinset]; exact hI.indep
    · rw [finite.coe_toFinset]; exact hI.closure_eq_closure.symm
  choose P p ind span using chooseBasis
  have sz (j) : (P j).card ≤ k := (card_le_card (p j)).trans (card_image_le.trans (card j))
  refine ⟨P,⟨fun j => (p j).trans (sub j),ind,?_,?_,fun j => by have := sz j; omega,?_,?_⟩,sz⟩
  · intro j l ne
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (sub j (p j hx))
    have inj := (card_image_iff (s:=univ) (f:=fun j => O j i)).mp
      (by rw [perm,d.size,card_univ,Fintype.card_fin])
    exact ne (inj (mem_univ _) (mem_univ _)
      ((locate j i x (p j hx) hi).2.trans (locate l i x (p l hy) hi).2.symm))
  · intro j i
    apply card_le_one.mpr
    intro x hx y hy
    exact (locate j i _ (p j (mem_inter.mp hx).1) (mem_inter.mp hx).2).2.symm.trans
      (locate j i _ (p j (mem_inter.mp hy).1) (mem_inter.mp hy).2).2
  · intro i
    have inc : univ.biUnion P ∩ B i ⊆ (univ.filter fun j => i ∈ L j).image (fun j => O j i) := by
      intro x hx
      obtain ⟨h,hi⟩ := mem_inter.mp hx
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp h
      obtain ⟨hl,eq⟩ := locate j i x (p j hj) hi
      exact mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hl⟩,eq⟩
    have := (card_le_card inc).trans (card_image_le.trans (loads i))
    omega
  · intro j H closed inside proper
    rw [d.omitCount]
    apply lt_of_not_ge
    intro few
    apply proper
    apply hit j H closed few
    have incl := M.closure_subset_closure inside
    rw [closed,← span] at incl
    exact (M.subset_closure (Q j) ((coe_subset.mpr (sub j)).trans d.ground)).trans incl

end RotaHighGirth.Growing.Loss
