module
public import RotaHighGirth.GrowingIntersection

/-! At the first crossing, girth makes both the current set and its
unions with the retained columns independent. Every nonheavy retained
label inside the current set can be charged to a missing row incidence. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing
open Finset RotaAllocation RotaRectangular
open scoped Classical
variable {E : Type*} [DecidableEq E] {ρ : Finset E → ℕ}
  {m n t K : ℕ} {H J : Finset E} {B : Fin m → Finset E}
  {V : Fin n → Finset E} {R : Finset (Fin n)}

theorem rareInside (ind : ρ J = J.card)
    (rare : ∀ x ∉ H, (R.filter fun j => x ∈ V j).card ≤ (univ.filter fun i => x ∉ B i).card) :
    ∑ j ∈ R, ((V j \ H) ∩ J).card ≤ regularError ρ B J := by
  have one (j : Fin n) : ((V j \ H) ∩ J).card =
      ∑ x ∈ J \ H, if x ∈ V j then 1 else 0 := by
    rw [← card_filter]
    congr 1
    ext x
    simp
    tauto
  have two (i : Fin m) : ρ J - (B i ∩ J).card = ∑ x ∈ J, if x ∉ B i then 1 else 0 := by
    rw [ind,← card_filter,← card_sdiff]
    congr 1
    ext x
    simp
  unfold regularError
  simp_rw [one,two]
  rw [sum_comm,sum_comm (s:=univ)]
  apply le_trans _ (sum_le_sum_of_subset (show J \ H ⊆ J from sdiff_subset))
  apply sum_le_sum
  intro x hx
  rw [← card_filter,← card_filter]
  exact rare x (mem_sdiff.mp hx).2

theorem noCrossing (law : RankLaw ρ) (tk : t ≤ K)
    (girth : ∀ X, X.card + K ≤ n → ρ X = X.card)
    (col : ∀ j ∈ R, (V j).card ≤ t)
    (rare : ∀ x ∉ H, (R.filter fun j => x ∈ V j).card ≤ (univ.filter fun i => x ∉ B i).card)
    (many : 40*t*K < ∑ j ∈ R, (V j \ H).card)
    (close : n < ρ J + 10*K)
    (budget : 2*regularError ρ B J + retainedGain ρ V R J ≤ 4*t*(n - ρ J)) :
    n < ρ J + 2*K := by
  by_contra! cross
  have ind : ρ J = J.card := by
    have bound := law.bound J
    by_contra ne
    obtain ⟨X,hx,sz⟩ := exists_subset_card_eq (show ρ J + 1 ≤ J.card by omega)
    have := law.mono hx
    rw [girth X (by omega)] at this
    omega
  have q := rareInside ind rare
  have outside (j : Fin n) (hj : j ∈ R) :
      (V j \ H).card ≤ ((V j \ H) ∩ J).card + (ρ (J ∪ V j) - ρ J) := by
    have := col j hj
    have := card_union_le J (V j)
    rw [girth (J ∪ V j) (by omega),ind]
    have eq := card_sdiff_add_card_inter (V j \ H) J
    have eq' := card_sdiff_add_card_inter (V j) J
    have q' := card_union_add_card_inter (V j) J
    rw [union_comm] at q'
    have := card_le_card (sdiff_subset_sdiff (show V j \ H ⊆ V j from sdiff_subset) (Subset.refl J))
    omega
  have h := sum_le_sum outside
  rw [sum_add_distrib] at h
  have le : 4*t*(n - ρ J) ≤ 40*t*K := by
    have := Nat.mul_le_mul_left (4*t) (by omega : n - ρ J ≤ 10*K)
    linarith
  unfold retainedGain at budget
  omega


/-- Data supplied by a failed vacancy search after the exceptional rows have
been arranged for this round. The ground elements here are labels. -/
structure FailedRound [Fintype E] (ρ : Finset E → ℕ) (B : Fin m → Finset E)
    (C : Finset (Fin n)) (H J : Finset E) (W : Fin n → Finset E)
    (t K : ℕ) where
  V : Fin n → Finset E
  T : Fin n → Finset E
  U : Fin m → Finset E
  F : Fin n → Finset E
  old : ∀ j ∈ Cᶜ, V j ⊆ W j
  keep : ∀ j ∈ Cᶜ, V j ⊆ T j
  col : ∀ j ∈ Cᶜ, (V j).card ≤ t
  rare : ∀ x ∉ H, (Cᶜ.filter fun j => x ∈ V j).card ≤ (univ.filter fun i => x ∉ B i).card
  many : 40*t*K < ∑ j ∈ Cᶜ, (V j \ H).card
  reserved : ∀ A, t*(n - ρ (A ∪ J)) ≤ ∑ j ∈ C, (ρ (A ∪ T j) - ρ A)
  source : ∀ i, U i ⊆ B i
  often : ∀ x ∈ univ.biUnion U, (univ.filter fun j => x ∉ F j).card ≤ n/4
  common : ∀ j, n ≤ 2*(univ.filter fun i => U i ⊆ F j).card
  fixed : ∀ j, T j ⊆ F j
  fail : ∑ j, ρ (F j) < ∑ i, (U i).card + n*t
  short : ∀ j, n ≤ ρ (F j) + 2*K

/-- Abstract termination of the exceptional-row iteration. A state records
the current intersection and the surviving exceptional entries outside
the reserve. If each failed search supplies the incidence data above,
some round must succeed. -/
theorem exceptionalTermination [Fintype E] {C : Finset (Fin n)} {Goal : Prop}
    (law : RankLaw ρ) (full : ρ univ = n)
    (dim : m+t=n) (pos : 0 < n) (sparse : 3*t ≤ n) (tk : t ≤ K) (kp : 0 < K)
    (rows : ∀ i, ρ (B i) = n ∧ (B i).card = n)
    (girth : ∀ X, X.card + K ≤ n → ρ X = X.card)
    (State : Finset E → (Fin n → Finset E) → Prop)
    (start : ∃ W, State univ W)
    (step : ∀ J W, State J W → n < ρ J + 2*K → ¬Goal →
      ∃ h : FailedRound ρ B C H J W t K, State (J ∩ univ.biUnion h.U) h.V) :
    Goal := by
  by_contra bad
  let feasible := fun r => ∃ J W, State J W ∧ n < ρ J + 2*K ∧
    2*regularError ρ B J + retainedGain ρ W Cᶜ J ≤ 4*t*(n - ρ J) ∧ ρ J = r
  have ex : ∃ r, feasible r := by
    obtain ⟨W,hw⟩ := start
    refine ⟨n,univ,W,hw,by omega,?_,full⟩
    simp [regularError,retainedGain,full,fun i => (rows i).2]
  obtain ⟨J,W,state,prev,bd,eq⟩ := Nat.find_spec ex
  obtain ⟨h,next⟩ := step J W state prev bad
  let A := univ.biUnion h.U
  have sub (i) : h.U i ⊆ A := subset_biUnion_of_mem _ (mem_univ i)
  obtain ⟨lt,close,budget⟩ := intersectFailure law
    (fun X => (law.mono (subset_univ X)).trans_eq full) dim pos
    (by omega : 4*(n/4) ≤ n) sparse (fun i => (rows i).1.trans (rows i).2.symm)
    sub h.source h.often h.common h.fixed h.fail (h.reserved A) h.short prev h.old h.keep bd
  have small := noCrossing law tk girth h.col h.rare h.many close budget
  exact (Nat.find_min ex (lt.trans_eq eq)) ⟨_,_,next,small,budget,rfl⟩

end RotaHighGirth.Growing
