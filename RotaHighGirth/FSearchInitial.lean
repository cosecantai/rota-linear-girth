module
public import RotaHighGirth.FSearchFailed

/-! Fill regular occurrences before any regular marks are imposed.
The column-dependent Rado theorem replaces the multi-root vacancy
forest. A failed inequality gives a common obstruction directly. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked RotaHighGirth.Growing
open scoped Classical
variable {E : Type*} [DecidableEq E] {m n t k K : ℕ} {μ : Finset (Occ n n) → ℕ}
  {ρ : Finset E → ℕ} {B : Fin m → Finset E} {T : Fin n → Finset E} {H : Finset E}
  {π : Occ n n → E} {σ : Fin m ↪ Fin n} {Z P : Board n n} {M R : Finset (Occ n n)}

variable [Fintype E] (p : Frame μ ρ B T σ π Z t)
include p

theorem Frame.hallFailure (_kp : 0 < K) (tk : t ≤ K) (few : n ≤ 2*m)
    (girth : ∀ X, X.card + K ≤ n → ρ X = X.card)
    {D : Finset (Occ n n)} (sub : D ⊆ (used Z)ᶜ)
    (bad : (∑ j, (μ (D ∪ Z j) - t)) < D.card) : Obstruct ρ B T t K := by
  let U := fun i => (row n (σ i) ∩ D).image π
  let F := fun j => cl ρ ((D ∪ Z j).image π)
  have src (i) : U i ⊆ B i := by
    rw [← p.rowLabels]
    exact image_mono π inter_subset_left
  have all (i j) : U i ⊆ F j :=
    (image_mono π (inter_subset_right.trans subset_union_left)).trans (cl_contains _ _)
  have allY (x) (hx : x ∈ univ.biUnion U) (j) : x ∈ F j := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact all i j hi
  have fixed (j) : T j ⊆ F j := by
    rw [← p.fixed]
    exact (image_mono π subset_union_right).trans (cl_contains _ _)
  have rk (j) : ρ (F j) = μ (D ∪ Z j) := (cl_rank p.labels _).trans (p.pull _).symm
  have fail : ∑ j, ρ (F j) < ∑ i, (U i).card + n*t := by
    unfold U
    rw [p.foldRows D sub]
    apply lt_of_le_of_lt _ (Nat.add_lt_add_right bad (n*t))
    rw [show n*t = ∑ _ : Fin n, t by simp,← sum_add_distrib]
    exact sum_le_sum fun j _ => by rw [rk];omega
  have short (j) : n ≤ ρ (F j) + 2*K := by
    by_contra! low
    let Y := univ.biUnion U
    have inc : Y ⊆ F j := fun x hx => allY x hx j
    have sy : Y.card ≤ ρ (F j) := (card_le_card inc).trans_eq
      (smallClosed p.labels girth (by omega)).symm
    have col (l : Fin n) (_ : l ∈ univ) : Y.card + t ≤ ρ (F l) + (T l ∩ Y).card := by
      have hy : Y ⊆ F l := fun x hx => allY x hx l
      have lower := p.labels.mono (union_subset (fixed l) hy)
      have := card_union_le (T l) Y
      have := p.colCard l
      rw [girth _ (by omega)] at lower
      have := card_union_add_card_inter (T l) Y
      omega
    have total := sum_le_sum col
    rw [sum_add_distrib,sum_add_distrib,sum_const,sum_const,card_univ,Fintype.card_fin,
      smul_eq_mul,smul_eq_mul] at total
    have count := sum_le_sum (s:=Y) (fun x _ => p.multiplicity src x)
    rw [sum_add_distrib,sum_const,smul_eq_mul,mul_comm Y.card] at count
    simp_rw [card_filter] at count
    rw [sum_comm,sum_comm (f:=fun x j => if x ∈ T j then 1 else 0)] at count
    have ux (i) : (∑ x ∈ Y, if x ∈ U i then 1 else 0) = (U i).card := by
      rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr (show U i ⊆ Y from
        subset_biUnion_of_mem _ (mem_univ i))]
    have tx (j) : (∑ x ∈ Y, if x ∈ T j then 1 else 0) = (T j ∩ Y).card := by
      rw [← card_filter,filter_mem_eq_inter,inter_comm]
    simp_rw [ux,tx] at count
    omega
  refine ⟨U,F,src,?_,?_,fixed,fail,short⟩
  · intro x hx
    simp [allY x hx]
  intro j
  simpa [all] using few

theorem Frame.initial (kp : 0 < K) (tk : t ≤ K) (few : n ≤ 2*m)
    (girth : ∀ X, X.card + K ≤ n → ρ X = X.card) :
    (∃ Q, Fit (used Z) μ Q ∧ Holds Z Q ∧ used Q = univ) ∨ Obstruct ρ B T t K := by
  let D := (used Z)ᶜ
  let nu (j) (S : Finset (Occ n n)) := μ (S ∪ Z j) - t
  have lo (j) (S : Finset (Occ n n)) : t ≤ μ (S ∪ Z j) :=
    (p.size j).symm.trans_le ((p.special.ind j).symm.trans_le (p.law.mono subset_union_right))
  have laws (j) : RankLaw (nu j) := by
    constructor
    · intro S
      have a := p.law.sub S (Z j)
      rw [p.special.ind,p.size] at a
      have := p.law.bound S
      unfold nu;omega
    · intro S A sub
      exact Nat.sub_le_sub_right (p.law.mono (union_subset_union sub (Subset.refl _))) _
    intro S A
    have q := p.law.sub (S ∪ Z j) (A ∪ Z j)
    rw [show (S ∪ Z j) ∩ (A ∪ Z j) = (S ∩ A) ∪ Z j by ext;simp;tauto,
      show S ∪ Z j ∪ (A ∪ Z j) = S ∪ A ∪ Z j by ext;simp] at q
    have := lo j (S ∩ A)
    have := lo j (S ∪ A)
    unfold nu;omega
  by_cases hall : ∀ U ⊆ D, U.card ≤ ∑ j, nu j U
  · obtain ⟨Q,part,_,ind⟩ := RotaAllocation.select D (fun _ => D) nu laws
      (fun _ => Subset.refl _) (fun U hu => by simp only [inter_eq_left.mpr hu];exact hall U hu)
    let P := fun j => Q j ∪ Z j
    have no (i j) : Disjoint (Q i) (Z j) := disjoint_left.mpr fun e he hz =>
      mem_compl.mp (part.1 i he) (mem_used.mpr ⟨j,hz⟩)
    have fit : Fit (used Z) μ P := by
      refine ⟨⟨?_,fun i l => (card_le_card inter_subset_right).trans_eq (row_card n l),?_⟩,?_⟩
      · intro j
        have h := ind j
        have := lo j (Q j)
        unfold nu at h
        unfold P
        rw [card_union_of_disjoint (no j j),p.size]
        omega
      · intro x i j hi hj
        rcases mem_union.mp hi with hi|hi <;> rcases mem_union.mp hj with hj|hj
        · exact (part.2 x (part.1 i hi)).unique hi hj
        · exact (disjoint_left.mp (no i j) hi hj).elim
        · exact (disjoint_left.mp (no j i) hj hi).elim
        exact p.special.unique hi hj
      intro j
      apply (p.special.separate j).sub
      intro x hx
      obtain ⟨a,b⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_union.mp a).resolve_left (fun q =>
        mem_compl.mp (part.1 j q) b),b⟩
    refine Or.inl ⟨P,fit,fun _ => subset_union_right,eq_univ_of_forall fun x => ?_⟩
    by_cases d : x ∈ used Z
    · obtain ⟨j,h⟩ := mem_used.mp d
      exact mem_used.mpr ⟨j,mem_union_right _ h⟩
    obtain ⟨j,h,_⟩ := part.2 x (mem_compl.mpr d)
    exact mem_used.mpr ⟨j,mem_union_left _ h⟩
  push Not at hall
  obtain ⟨U,hu,bad⟩ := hall
  exact Or.inr (p.hallFailure kp tk few girth hu bad)

end RotaHighGirth.Fixed
