module
public import RotaSmallExcess.Allocation
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.Linarith

/-! The standalone fractional rounding lemma, Lemma 2.2.
Assign each edge to one of its endpoints. The left endpoint pays
for an unselected edge, the right for a selected edge. -/

@[expose] public section
namespace RotaSmallExcess
open Finset RotaAllocation
open scoped Classical
variable {E X Y : Type*} [DecidableEq E] [Fintype X] [Fintype Y]

private theorem quotaLaw (d : ℕ) : RankLaw (fun U : Finset E => min d U.card) := by
  refine ⟨fun _ => min_le_right _ _,fun _ _ h => min_le_min_left _ (card_le_card h),?_⟩
  intro S T
  have := card_union_add_card_inter S T
  have := card_le_card (inter_subset_left (s₁ := S) (s₂ := T))
  have := card_le_card (inter_subset_right (s₁ := S) (s₂ := T))
  omega

private theorem quota (D : Finset E) (P : X → Finset E) (d : X → ℕ) (w : X → E → ℝ)
    (sub : ∀ x, P x ⊆ D) (valid : ∀ x e, e ∈ D → 0 ≤ w x e ∧ w x e ≤ 1)
    (supp : ∀ x e, e ∈ D → e ∉ P x → w x e = 0)
    (bound : ∀ x, (∑ e ∈ P x, w x e) ≤ d x)
    (unit : ∀ e ∈ D, ∑ x, w x e = 1) :
    ∃ Q : X → Finset E, Partition D Q ∧ (∀ x, Q x ⊆ P x) ∧ ∀ x, (Q x).card ≤ d x := by
  have hall (U : Finset E) (hu : U ⊆ D) : U.card ≤ ∑ x, min (d x) (U ∩ P x).card := by
    have b (x : X) : (∑ e ∈ U, w x e) ≤ (min (d x) (U ∩ P x).card : ℕ) := by
      rw [←sum_subset (inter_subset_left (s₁ := U) (s₂ := P x)) (by
        intro e he hn
        exact supp x e (hu he) (fun h => hn (mem_inter.mpr ⟨he,h⟩))),Nat.cast_min]
      refine le_min ((sum_le_sum_of_subset_of_nonneg inter_subset_right
        (fun e he _ => (valid x e (sub x he)).1)).trans (bound x)) ?_
      simpa using sum_le_sum (s := U ∩ P x) (fun e he => (valid x e (hu (mem_inter.mp he).1)).2)
    have h := sum_le_sum (s := univ) (fun x _ => b x)
    rw [sum_comm,sum_congr rfl (fun e he => unit e (hu he)),sum_const,nsmul_eq_mul,mul_one] at h
    rw [←Nat.cast_sum] at h
    exact_mod_cast h
  obtain ⟨Q,hQ,hsub,hc⟩ := select D P (fun x U => min (d x) U.card) (fun _ => quotaLaw _) sub hall
  exact ⟨Q,hQ,hsub,fun x => (hc x).symm.trans_le (min_le_left _ _)⟩

/-- Round real edge weights in [0,1] to a subset of edges preserving every
integral left demand and respecting every integral right capacity. -/
theorem roundEdges (D : Finset E) (x : E → X) (y : E → Y) (w : E → ℝ)
    (d : X → ℕ) (c : Y → ℕ) (valid : ∀ e ∈ D, 0 ≤ w e ∧ w e ≤ 1)
    (left : ∀ a, (∑ e ∈ D with x e = a, w e) = d a)
    (right : ∀ b, (∑ e ∈ D with y e = b, w e) ≤ c b) :
    ∃ S ⊆ D, (∀ a, (S.filter (fun e => x e = a)).card = d a) ∧
      (∀ b, (S.filter (fun e => y e = b)).card ≤ c b) := by
  let L (a : X) := D.filter fun e => x e = a
  let R (b : Y) := D.filter fun e => y e = b
  let P : X ⊕ Y → Finset E := Sum.elim L R
  let cost : X ⊕ Y → ℕ := Sum.elim (fun a => (L a).card - d a) c
  let val : X ⊕ Y → E → ℝ := Sum.elim
    (fun a e => if x e = a then 1-w e else 0)
    (fun b e => if y e = b then w e else 0)
  have sub (i) : P i ⊆ D := by cases i <;> exact filter_subset _ _
  have ok (i) (e) (he : e ∈ D) : 0 ≤ val i e ∧ val i e ≤ 1 := by
    obtain ⟨h1,h2⟩ := valid e he
    cases i <;> simp only [val,Sum.elim_inl,Sum.elim_inr] <;> split <;> constructor <;> linarith
  have supp (i) (e) (he : e ∈ D) (h : e ∉ P i) : val i e = 0 := by
    cases i <;> simp [P,L,R,val,he] at h ⊢ <;> simp [h]
  have size (a : X) : d a ≤ (L a).card := by
    have le : (d a : ℝ) ≤ (L a).card := by
      rw [←left]
      simpa [L] using sum_le_sum (s := L a) (fun e he => (valid e (mem_filter.mp he).1).2)
    exact_mod_cast le
  have bound (i) : (∑ e ∈ P i, val i e) ≤ cost i := by
    cases i with
    | inl a =>
      change (∑ e ∈ L a, if x e = a then 1-w e else 0) ≤ ((L a).card - d a : ℕ)
      rw [sum_congr rfl (g := fun e => 1-w e) (fun e he => ite_eq_left (mem_filter.mp he).2),
        sum_sub_distrib,Nat.cast_sub (size a)]
      simp [L,left]
    | inr b =>
      change (∑ e ∈ R b, if y e = b then w e else 0) ≤ c b
      rw [sum_congr rfl (g := w) (fun e he => ite_eq_left (mem_filter.mp he).2)]
      exact right b
  have unit (e) (_ : e ∈ D) : ∑ i, val i e = 1 := by
    rw [Fintype.sum_sum_type]
    simp [val]
  obtain ⟨Q,part,hq,cap⟩ := quota D P cost val sub ok supp bound unit
  have chooseSub (a : X) : ∃ T ⊆ L a \ Q (.inl a), T.card = d a := by
    have c' : (Q (.inl a)).card ≤ (L a).card - d a := cap _
    have h := card_sdiff_add_card_eq_card (hq (.inl a))
    change (L a \ Q (.inl a)).card + _ = (L a).card at h
    exact exists_subset_card_eq (by have := size a; omega)
  choose T ht hc using chooseSub
  have fromL (a : X) : T a ⊆ L a := (ht a).trans sdiff_subset
  let S := univ.biUnion T
  refine ⟨S,?_,?_,?_⟩
  · intro e he
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    exact (mem_filter.mp (fromL a ha)).1
  · intro a
    rw [←hc]
    congr 1; ext e
    constructor
    · intro he
      obtain ⟨he,hx⟩ := mem_filter.mp he
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp he
      exact ((mem_filter.mp (fromL i hi)).2.symm.trans hx) ▸ hi
    · intro he
      exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨a,mem_univ _,he⟩,(mem_filter.mp (fromL a he)).2⟩
  · intro b
    apply le_trans _ (show (Q (.inr b)).card ≤ c b from cap _)
    apply card_le_card
    intro e he
    obtain ⟨he,hy⟩ := mem_filter.mp he
    obtain ⟨a,_,ha⟩ := mem_biUnion.mp he
    obtain ⟨hd,hx⟩ := mem_filter.mp (fromL a ha)
    obtain ⟨i,hi,_⟩ := part.2 e hd
    cases i with
    | inl i =>
      have h : e ∈ L i := hq _ hi
      have ie := (mem_filter.mp h).2.symm.trans hx
      exact False.elim ((mem_sdiff.mp (ht a ha)).2 (ie ▸ hi))
    | inr j =>
      have h : e ∈ R j := hq _ hi
      exact ((mem_filter.mp h).2.symm.trans hy) ▸ hi

end RotaSmallExcess
