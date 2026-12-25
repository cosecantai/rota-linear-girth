module
public import RotaHighGirth.FSearchAnchors

/-! The fixed-entry search, prior to projecting back to ordinary labels. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked RotaHighGirth.Growing
open scoped Classical
variable {E : Type*} [DecidableEq E] {m n t k K : ℕ} {μ : Finset (Occ n n) → ℕ}
  {ρ : Finset E → ℕ} {B : Fin m → Finset E} {T : Fin n → Finset E} {H : Finset E}
  {π : Occ n n → E} {σ : Fin m ↪ Fin n} {Z P : Board n n} {M R : Finset (Occ n n)}


theorem transverseFreq (X : Fin t → Fin n → E) (rows : ∀ i, Function.Injective (X i)) (x : E) :
    freq (fun j => univ.image fun i => X i j) x ≤ t := by
  let A := fun i => univ.filter fun j => X i j = x
  have sub : (univ.filter fun j => x ∈ univ.image fun i => X i j) ⊆ univ.biUnion A := by
    intro j hj
    obtain ⟨i,hi,eq⟩ := mem_image.mp (mem_filter.mp hj).2
    exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
  have atMost (i) (_ : i ∈ univ) : (A i).card ≤ 1 :=
    card_le_one.mpr fun _ h _ g => rows i ((mem_filter.mp h).2.trans (mem_filter.mp g).2.symm)
  exact (card_le_card sub).trans (card_biUnion_le.trans ((sum_le_sum atMost).trans_eq (by simp)))

theorem solve [Fintype E] {τ : Fin t ↪ Fin n} (split : Split σ τ)
    (pos : 0 < k) (wide : 1000*k ≤ n) (kp : 0 < K) (tk : t ≤ K)
    (few : t ≤ k) (smallK : K ≤ 2*k)
    (law : RowRank n n μ) (labels : RankLaw ρ)
    (pull : ∀ S, μ S = ρ (S.image π))
    (rowLabels : ∀ i, (row n (σ i)).image π = B i)
    (X : Fin t → Fin n → E) (rows : ∀ i, Function.Injective (X i))
    (fixed : ∀ i j, π (τ i,j) = X i j)
    (ind : ∀ j, ρ (univ.image fun i => X i j) = t)
    (girth : ∀ A, A.card + K ≤ n → ρ A = A.card)
    (small : ∀ i, (B i \ H).card ≤ k)
    (rare : ∀ x ∉ H, freq B x + 30*k ≤ n) :
    (∃ V, Fit (marked m π H) μ V ∧ used V = univ ∧
      ∀ j, count (marked m π H) (V j) ≤ n/100) ∨
      Obstruct ρ B (fun j => univ.image fun i => X i j) t K := by
  have dim := split.dim
  have fixed' (j) : (anchors τ j).image π = univ.image fun i => X i j := by
    rw [anchors,image_image]
    exact image_congr fun i _ => fixed i j
  have p := split.frame law labels pull rowLabels fixed' ind (transverseFreq X rows)
  have narrow (i) : count (marked m π H) (row n (σ i)) ≤ k := by
    apply le_trans _ (small i)
    apply card_le_card_of_injOn π
    · intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      refine mem_sdiff.mpr ⟨?_,fun h => split.safe π H i x a h b⟩
      rw [← rowLabels]
      exact mem_image_of_mem _ a
    exact (card_image_iff.mp (p.imageCard (p.regInd i))).mono (coe_subset.mpr inter_subset_left)
  rcases p.initial kp tk (by omega) girth with ⟨Q,fit,hz,all⟩|h
  · rcases introduce law wide pos fit hz all (split.bolted π H) (split.total few narrow) with
      ⟨V,v,_,cov,cap⟩|bad
    · exact Or.inl ⟨V,v,cov,fun j => by have := cap j;omega⟩
    exact Or.inr (p.failed bad kp tk few smallK girth narrow (split.safe π H) rare)
  exact Or.inr h

theorem naturalSplit (m t : ℕ) : Split (Fin.castAddEmb t) (Fin.natAddEmb m (m:=t)) := by
  refine ⟨rfl,fun i => i.isLt,fun i => Nat.le_add_right _ _,?_⟩
  intro i
  induction i using Fin.addCases with
  | left i => exact Or.inl ⟨i,rfl⟩
  | right i => exact Or.inr ⟨i,rfl⟩

end RotaHighGirth.Fixed
