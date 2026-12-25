module
public import RotaHighGirth.FSearchVisit

/-! Each pivot charges two copies of the regular row sets. The bound on
registered marks controls the exceptional rows at each final column. -/
@[expose] public section
noncomputable section
open Finset RotaAllocation RotaRectangular RotaRectangular.Capacity
namespace RotaHighGirth.Fixed
open RotaHighGirth.Marked
variable {m r k : ℕ} {μ : Finset (Occ m r) → ℕ} {P Q G : Board m r}
  {M R : Finset (Occ m r)} {b j : Fin m} {x : Occ m r}
  {L : Finset (Fin m)} {f : Occ m r → Fin m}

variable {a : ℕ}

theorem Visits.pivot (σ : Fin a ↪ Fin m)
    (small : ∀ i, count M (row r (σ i)) ≤ k)
    (hist : Visits k μ M P L R f G) (s : Setup k μ M P L)
    (stop : ∀ j Q, Tracked k μ M P L R f G j Q → ∀ x ∉ R, ok M (Q j) x → x ∈ cl μ (Q j))
    (T F : Finset (Occ m r)) (w : Tracked k μ M P L R f G j Q)
    (out : x ∉ cl μ (Q j ∪ T)) :
    2*(∑ i : Fin a, if x ∈ cl μ (T ∪ (row r (σ i) \ R)) then wt μ F (row r (σ i) \ R) else 0) ≤
    ∑ k, if x ∈ cl μ (T ∪ (P k \ R)) then wt μ F (P k \ R) else 0 := by
  have law := s.law
  let U (i : Fin a) := row r (σ i) \ R
  let W (k : Fin m) := P k \ R
  let I := univ.filter fun i => x ∈ cl μ (T ∪ U i)
  let J := univ.filter fun k => x ∈ cl μ (T ∪ W k)
  rw [← sum_filter, ← sum_filter]
  change 2*(∑ i ∈ I, wt μ F (U i)) ≤ ∑ k ∈ J, wt μ F (W k)
  have rows : I.image σ ⊆ (Q j ∩ M).image Prod.fst := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    by_contra absent
    have sub : U i ⊆ cl μ (Q j) := by
      intro y hy
      obtain ⟨e,h⟩ := mem_sdiff.mp hy
      exact stop j Q w y h (fun _ z hz eq => absent
        (mem_image.mpr ⟨z,hz,eq.trans (mem_row.mp e)⟩))
    have big := cl_mono law.toRankLaw
      (show T ∪ U i ⊆ cl μ (Q j ∪ T) from union_subset
        (subset_union_right.trans (cl_contains _ _))
        (sub.trans (cl_mono law.toRankLaw subset_union_left))) (mem_filter.mp hi).2
    rw [cl_idem law.toRankLaw] at big
    exact out big
  have size : I.card ≤ limit m k := by
    rw [← card_image_of_injective I σ.injective]
    exact (card_le_card rows).trans (card_image_le.trans w.lean)
  rcases I.eq_empty_or_nonempty with he|hne
  · rw [he,sum_empty,mul_zero]
    exact sum_nonneg fun k _ => wt_nonneg _ _ _
  obtain ⟨i,hi,hm⟩ := exists_max_image I (fun i => wt μ F (U i)) hne
  let K := univ.filter fun k => U i ⊆ cl μ (W k)
  have sub : K ⊆ J := by
    intro k hk
    have inc : U i ⊆ cl μ (W k) := (mem_filter.mp hk).2
    have big := cl_mono law.toRankLaw
      (show T ∪ U i ⊆ cl μ (T ∪ W k) from union_subset
        (subset_union_left.trans (cl_contains _ _))
        (inc.trans (cl_mono law.toRankLaw subset_union_right))) (mem_filter.mp hi).2
    rw [cl_idem law.toRankLaw] at big
    exact mem_filter.mpr ⟨mem_univ _,big⟩
  have le : 2*I.card ≤ K.card := by
    apply le_trans _ (hist.plenty s stop (σ i) (small i))
    have := s.wide
    unfold limit at size
    omega
  calc
    _ ≤ 2*(∑ _i ∈ I, wt μ F (U i)) := mul_le_mul_of_nonneg_left (sum_le_sum hm) (by norm_num)
    _ ≤ ∑ _k ∈ K, wt μ F (U i) := by
      simp only [sum_const,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast le) (wt_nonneg _ _ _)
    _ ≤ ∑ k ∈ K, wt μ F (W k) := sum_le_sum fun k hk =>
      wt_le law.toRankLaw (mem_filter.mp hk).2
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => wt_nonneg _ _ _

theorem Visits.compare (σ : Fin a ↪ Fin m)
    (small : ∀ i, count M (row r (σ i)) ≤ k)
    (hist : Visits k μ M P L R f G) (s : Setup k μ M P L)
    (stop : ∀ j Q, Tracked k μ M P L R f G j Q → ∀ x ∉ R, ok M (Q j) x → x ∈ cl μ (Q j))
    (j : Fin m) :
    2*(∑ i, ((row r (σ i) \ R).card - μ (P j \ R))) ≤
      ∑ l, (μ (P l \ R) - μ (P j \ R)) := by
  classical
  have law := s.law
  let U (i : Fin a) := row r (σ i) \ R
  let W (j : Fin m) := P j \ R
  let F := W j
  let H (L : Finset (Occ m r)) := 2*(∑ i, cost μ F L (U i)) ≤ ∑ k, cost μ F L (W k)
  have final : H F := by
    apply hist j H
    · intro T ht
      have z (A : Finset (Occ m r)) : cost μ F T A = 0 := by
        have le := (law.mono (subset_univ (T ∪ A))).trans_eq law.full
        change μ T = r at ht
        unfold Capacity.cost Capacity.rise; simp [ht,Nat.sub_eq_zero_of_le le]
      simp [H,z]
    · intro L x Q w out ih
      have no := mt (show x ∈ cl μ L → x ∈ cl μ (Q j ∪ L) from fun h =>
        cl_mono law.toRankLaw subset_union_right h) out
      unfold H at ih ⊢
      simp only [cost_step law no, sum_add_distrib]
      rw [mul_add]
      exact add_le_add ih (hist.pivot σ small s stop L F w out)
  unfold H at final
  simp only [cost_end law.toRankLaw] at final
  have indU (i : Fin a) : μ (U i) = (U i).card :=
    indepSubset law.toRankLaw ((law.rows (σ i)).trans (row_card r (σ i)).symm) sdiff_subset
  simp_rw [indU] at final
  exact_mod_cast final

theorem Visits.common (σ : Fin a ↪ Fin m) (wide : 2*m ≤ 3*a)
    (hist : Visits k μ M P L R f G) (s : Setup k μ M P L) (bd : Bounded P G R)
    (near : Near P R)
    (stop : ∀ j Q, Tracked k μ M P L R f G j Q → ∀ x ∉ R, ok M (Q j) x → x ∈ cl μ (Q j))
    (j : Fin m) :
    m ≤ 2*(univ.filter fun i => row r (σ i) \ R ⊆ cl μ (P j \ R)).card := by
  let Y := univ.filter fun i => row r (σ i) \ R ⊆ cl μ (P j \ R)
  let D := (P j ∩ M) ∪ G j
  have sub : Yᶜ.image σ ⊆ D.image Prod.fst := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have not : ¬row r (σ i) \ R ⊆ cl μ (P j \ R) :=
      fun h => mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,h⟩)
    obtain ⟨e,he,out⟩ := not_subset.mp not
    obtain ⟨Q,w,exc⟩ := hist.expose s.law j e out
    by_contra absent
    apply exc (stop j Q w e (mem_sdiff.mp he).2 _)
    intro _ x hx eq
    exact absent (mem_image.mpr ⟨x,w.seen near hx,eq.trans (mem_row.mp (mem_sdiff.mp he).1)⟩)
  have h := (card_le_card sub).trans (card_image_le.trans (card_union_le ..))
  rw [card_image_of_injective _ σ.injective,card_compl,Fintype.card_fin] at h
  have home := s.homeBound j
  unfold count at home
  have := bd j
  have := near j
  have := s.wide
  change m ≤ 2*Y.card
  omega

end RotaHighGirth.Fixed
