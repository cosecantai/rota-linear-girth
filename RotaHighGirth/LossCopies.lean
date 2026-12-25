module
public import RotaHighGirth.LossTheorem

/-! Pull back a matroid along the projection from row-indexed occurrences to labels. The rank hypothesis is on indexed sets, so repetitions count separately in the size and only once in the rank. -/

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


def copies (B : Fin n → Finset E) (i : Fin n) := (B i).image (Prod.mk i)

theorem copyImage (B : Fin n → Finset E) (i) :
    Prod.snd '' (↑(copies B i) : Set (Fin n × E)) = ↑(B i) := by
  rw [copies,coe_image,Set.image_image]
  simp

theorem copiesSeparate (B : Fin n → Finset E) (i j : Fin n) (ne : i ≠ j) :
    Disjoint (copies B i) (copies B j) := by
  apply disjoint_left.mpr
  intro x hx hy
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,eq⟩ := mem_image.mp hy
  exact ne (congrArg Prod.fst eq.symm)

omit [DecidableEq E] in
theorem copyBase (pos : 0 < n) (A : Finset (Fin n × E)) :
    (M.comap (Prod.snd : Fin n × E → E)).IsBase A ↔ M.IsBase (Prod.snd '' (↑A : Set (Fin n × E))) ∧
      Set.InjOn (Prod.snd : Fin n × E → E) ↑A := by
  have onto : Function.Surjective (Prod.snd : Fin n × E → E) :=
    fun x => ⟨(⟨0,pos⟩,x),rfl⟩
  rw [Matroid.comap_isBase_iff,Set.image_preimage_eq _ onto,Matroid.isBasis_ground_iff]
  refine ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,?_⟩⟩
  exact Set.image_subset_iff.mp h.1.subset_ground

theorem copiesBase (rows : ∀ i, M.IsBase (B i)) (i) :
    (M.comap (Prod.snd : Fin n × E → E)).IsBase (copies B i) := by
  rw [copyBase (Fin.pos i),copyImage]
  refine ⟨rows i,?_⟩
  intro x hx y hy eq
  obtain ⟨u,_,rfl⟩ := mem_image.mp hx
  obtain ⟨v,_,rfl⟩ := mem_image.mp hy
  exact congrArg (Prod.mk i) eq

theorem copiesRank (rows : ∀ i, M.IsBase (B i)) (pos : 0 < n) (rk : M.eRank = n) :
    (M.comap (Prod.snd : Fin n × E → E)).eRank = n := by
  let i : Fin n := ⟨0,pos⟩
  rw [← (copiesBase rows i).encard_eq_eRank,← rk,← (rows i).encard_eq_eRank,
    Set.encard_coe_eq_coe_finsetCard,Set.encard_coe_eq_coe_finsetCard,copies,
    card_image_of_injective _ (fun _ _ eq => congrArg Prod.snd eq)]

theorem projectGrid (pos : 0 < n) (G : Fin n → Fin n → Fin n × E)
    (rows : ∀ i, Function.Injective (fun j => G j i) ∧
      univ.image (fun j => G j i) = copies B i)
    (cols : ∀ j, Function.Injective (G j) ∧ (M.comap (Prod.snd : Fin n × E → E)).IsBase (univ.image (G j))) :
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  let F (j i) := (G j i).2
  refine ⟨F,?_,?_⟩
  · intro i
    have im : univ.image (fun j => F j i) = B i := by
      apply coe_injective
      rw [← copyImage B i,← (rows i).2,coe_image,coe_image,Set.image_image]
    refine ⟨?_,im⟩
    intro j l eq
    apply (rows i).1
    have first (t) : (G t i).1 = i := by
      have mem : G t i ∈ copies B i := (rows i).2 ▸ mem_image_of_mem (fun j => G j i) (mem_univ t)
      obtain ⟨z,_,e⟩ := mem_image.mp mem
      exact congrArg Prod.fst e.symm
    exact Prod.ext ((first j).trans (first l).symm) eq
  intro j
  obtain ⟨inj,bases⟩ := cols j
  rw [copyBase pos,coe_image,Set.image_image] at bases
  refine ⟨?_,?_⟩
  · intro i l eq
    exact inj (bases.2 ⟨i,Finset.mem_coe.mpr (mem_univ i),rfl⟩
      ⟨l,Finset.mem_coe.mpr (mem_univ l),rfl⟩ eq)
  rw [coe_image]
  exact bases.1

theorem overlapRankLossGrid :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → 10^6*k^2 ≤ n →
    ∀ {E : Type*} [DecidableEq E] (M : Matroid E) (B : Fin n → Finset E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ A : Finset (Fin n × E), (∀ x ∈ A, x.2 ∈ B x.1) → A.card = n →
      ((n-k : ℕ) : ℕ∞) ≤ M.eRk (Prod.snd '' (↑A : Set (Fin n × E)))) →
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  obtain ⟨N,th⟩ := uniformRankLossGrid
  refine ⟨N,?_⟩
  intro n hn k pos size E _ M B rk rows loss
  have np : 0 < n := by nlinarith
  have count (A : Finset (Fin n × E)) (sub : A ⊆ univ.biUnion (copies B)) (sz : A.card = n) :
      ((n-k : ℕ) : ℕ∞) ≤ (M.comap (Prod.snd : Fin n × E → E)).eRk A := by
    rw [M.eRk_comap]
    refine loss A ?_ sz
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (sub hx)
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact hu
  obtain ⟨G,r,c⟩ := th n hn k pos size _ _ (copiesRank rows np rk)
    (copiesBase rows) (copiesSeparate B) count
  exact projectGrid np G r c

end RotaHighGirth.Growing.Loss
