module
public import RotaHighGirth.GrowingRealize

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

/-- Count the occurrences of a single label among the cells of one line. -/
private theorem lineCount {F : Finset (Fin n)} {f : Fin n → E}
    (inj : Set.InjOn f F) (x : E) :
    (if x ∈ F.image f then 1 else 0 : ℕ) =
      (univ.filter fun i => i ∈ F ∧ f i = x).card := by
  by_cases h : x ∈ F.image f
  · rw [ite_eq_left h]
    obtain ⟨i,hi,hx⟩ := mem_image.mp h
    symm
    apply card_eq_one.mpr
    refine ⟨i,?_⟩
    ext j
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ⟨fun hj => inj hj.1 hi (hj.2.trans hx.symm),by rintro rfl; exact ⟨hi,hx⟩⟩
  rw [ite_eq_right h]
  exact (card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun i hi =>
    h (mem_image.mpr ⟨i,(mem_filter.mp hi).2⟩))).symm

theorem PartialRows.frequencies (h : PartialRows B R S O L) (e : E) :
    freq B e = freq R e + freq S e := by
  have col (j : Fin n) : (if e ∈ S j then 1 else 0 : ℕ) =
      (univ.filter fun i => i ∈ L j ∧ O j i = e).card := by
    rw [h.col]
    exact lineCount (h.inj j) e
  have row (i : Fin n) : (if e ∈ B i then 1 else 0 : ℕ) =
      (if e ∈ R i then 1 else 0 : ℕ) + (univ.filter fun j => i ∈ L j ∧ O j i = e).card := by
    let F := taken L i
    let f (j : Fin n) := O j i
    have eq : B i = F.image f ∪ R i := h.row i
    have total : (F.image f ∪ R i).card = F.card + (R i).card := by
      rw [← eq,h.bases,h.sizes]
    have le : (F.image f).card ≤ F.card := card_image_le
    have ub := card_union_le (F.image f) (R i)
    have inj : Set.InjOn f F := card_image_iff.mp (by omega)
    have disj : Disjoint (F.image f) (R i) := card_union_eq_card_add_card.mp (by omega)
    have cnt : (if e ∈ F.image f then 1 else 0 : ℕ) =
        (univ.filter fun j => i ∈ L j ∧ O j i = e).card := by
      simpa only [f,F,mem_taken] using lineCount inj e
    rw [eq,← cnt]
    by_cases a : e ∈ F.image f
    · simp [a,disjoint_left.mp disj a]
    simp [a]
  have rr := sum_congr (s₁ := univ) rfl (fun i _ => row i)
  rw [sum_add_distrib,countEdges univ univ (fun i j => i ∈ L j ∧ O j i = e)] at rr
  have cc := sum_congr (s₁ := univ) rfl (fun j _ => col j)
  rw [← cc,← card_filter,← card_filter,← card_filter] at rr
  exact rr

theorem PartialRows.supplyUpper (h : PartialRows B R S O L) (X : Finset E) :
    supply (pool R) label X + ∑ j, (X ∩ S j).card ≤ n*X.card := by
  rw [poolSupply,sumFrequency,← sum_add_distrib,mul_comm n]
  have bound (e : E) (_ : e ∈ X) : freq R e + freq S e ≤ n := by
    rw [← h.frequencies]
    unfold freq
    exact (card_le_univ _).trans_eq (Fintype.card_fin _)
  simpa only [sum_const,Nat.nsmul_eq_mul] using sum_le_sum bound

theorem supplyLower {r : ℝ} (lower : ∀ e ∈ H, r ≤ (freq R e : ℝ)) (sub : X ⊆ H) :
    r * X.card ≤ (supply (pool R) label X : ℝ) := by
  rw [poolSupply,Nat.cast_sum]
  simpa only [sum_const,nsmul_eq_mul,mul_comm] using
    sum_le_sum (s := X) (fun e he => lower e (sub he))

theorem virtualBound {V : Fin n → Finset E} {G : Finset E}
    (apart : ∀ j, Disjoint (V j) G)
    (available : ∀ e ∈ H, freq V e ≤ freq R e) (sub : X ⊆ H) :
    (∑ j, (V j ∩ X).card) ≤ supply (pool R) label (X \ G) := by
  have eq (j : Fin n) : V j ∩ X = (X \ G) ∩ V j := by
    ext e
    simp only [mem_inter,mem_sdiff]
    exact ⟨fun h => ⟨⟨h.2,disjoint_left.mp (apart j) h.1⟩,h.1⟩,fun h => ⟨h.2,h.1.1⟩⟩
  simp_rw [eq]
  rw [sumFrequency,poolSupply]
  exact sum_le_sum fun e he => available e (sub (mem_sdiff.mp he).1)

end RotaHighGirth.Growing
