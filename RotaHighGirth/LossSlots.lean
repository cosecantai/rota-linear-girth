module
public import RotaHighGirth.LossRisk

/-! Assemble free positions of the reserved array. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}

variable {a : ℝ} {D : Fin n → Finset E} {K : Set E} {i : Fin n}

def available (B P : Fin n → Finset E) (i : Fin n) := B i \ univ.biUnion P

def vacant (B P : Fin n → Finset E) (j : Fin n) :=
  univ.filter fun i => (P j ∩ B i).card = 0

def columns (B P : Fin n → Finset E) (i : Fin n) :=
  univ.filter fun j => i ∈ vacant B P j

def others (B P : Fin n → Finset E) (j i : Fin n) := ((vacant B P j).erase i).toList

structure Frozen (M : Matroid E) (B P : Fin n → Finset E) (k : ℕ) (a : ℝ) : Prop where
  rows : ∀ i, (B i).card = n
  sep : ∀ i j, i ≠ j → Disjoint (B i) (B j)
  loss : ∀ A ⊆ univ.biUnion B, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A
  sub : ∀ j, P j ⊆ univ.biUnion B
  ind : ∀ j, M.Indep (P j)
  distinct : ∀ i j, i ≠ j → Disjoint (P i) (P j)
  single : ∀ j i, (P j ∩ B i).card ≤ 1
  cap : ∀ j, (P j).card ≤ 3*k
  big : ∀ i, 98*n ≤ 100*(available B P i).card
  supply : ∀ j H, M.closure H = H → (↑(P j) : Set E) ⊆ H → ¬ M.E ⊆ H →
    90000*a*n ≤ ((misses (univ.biUnion (available B P)) H).card:ℝ)

theorem Frozen.width (h : Frozen M B P k a) (j) : n ≤ (vacant B P j).card + 3*k := by
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun i => P j ∩ B i) :=
    fun i _ l _ ne => (h.sep i l ne).mono inter_subset_right inter_subset_right
  have bound : ∑ i, (P j ∩ B i).card ≤ 3*k := by
    rw [← card_biUnion dis]
    exact (card_le_card (biUnion_subset.mpr fun i _ => inter_subset_left)).trans (h.cap j)
  have eq := sum_congr (s₁:=univ) rfl (fun i _ => show
      (if (P j ∩ B i).card = 0 then 1 else 0) + (P j ∩ B i).card = 1 by
    have := h.single j i; split <;> omega)
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const] at eq
  simp only [card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at eq
  unfold vacant
  omega

theorem Frozen.rowCount (h : Frozen M B P k a) (i) :
    (columns B P i).card = (available B P i).card := by
  have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
      (fun j => P j ∩ B i) :=
    fun j _ l _ ne => (h.distinct j l ne).mono inter_subset_left inter_subset_left
  have eq := sum_congr (s₁:=univ) rfl (fun j _ => show
      (if (P j ∩ B i).card = 0 then 1 else 0) + (P j ∩ B i).card = 1 by
    have := h.single j i; split <;> omega)
  have total : (univ.biUnion fun j => P j ∩ B i) = B i ∩ univ.biUnion P := by
    ext x
    simp [and_comm]
  rw [sum_add_distrib,← sum_filter,sum_const,sum_const,← card_biUnion dis,total] at eq
  simp only [card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at eq
  have size := card_sdiff_add_card_inter (B i) (univ.biUnion P)
  rw [h.rows] at size
  simp only [columns,vacant,mem_filter,mem_univ,true_and,available]
  omega

theorem Frozen.initial (h : Frozen M B P k a) :
    ∃ O : Fin n → Fin n → E, ∀ i, Set.InjOn (fun j => O j i) ↑(columns B P i) ∧
      (columns B P i).image (fun j => O j i) = available B P i := by
  have pick (i) : ∃ f : Fin n → E, Set.InjOn f ↑(columns B P i) ∧
      (columns B P i).image f = available B P i := by
    let e := Fintype.equivOfCardEq (α:=columns B P i) (β:=available B P i)
      (by rw [Fintype.card_coe,Fintype.card_coe,h.rowCount])
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < (B i).card by rw [h.rows]; exact Fin.pos i)
    let f (j : Fin n) := if g : j ∈ columns B P i then (e ⟨j,g⟩).val else x
    have val (j) (g : j ∈ columns B P i) : f j = (e ⟨j,g⟩).val := by simp [f,g]
    refine ⟨f,?_,?_⟩
    · intro j hj l hl eq
      rw [val j hj,val l hl] at eq
      exact congrArg Subtype.val (e.injective (Subtype.ext eq))
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
      rw [val j hj]
      exact Subtype.property _
    intro hy
    let v := e.symm ⟨y,hy⟩
    exact mem_image.mpr ⟨v.val,v.property,by rw [val _ v.property]; simp [v]⟩
  choose f hf using pick
  exact ⟨fun j i => f i j,hf⟩

theorem combinedMap (L : List (Fin n)) (D : Fin n → Finset E) :
    combined (L.map D) = L.toFinset.biUnion D := by
  induction L with
  | nil => simp [combined]
  | cons i L ih => simp [combined,ih]

theorem Frozen.cover (h : Frozen M B P k a) (j H) (cl : M.closure H = H)
    (inc : (↑(P j) : Set E) ⊆ H) (pr : ¬M.E ⊆ H) : Cover (available B P) H a := by
  let D := available B P
  have eq : misses (univ.biUnion D) H = univ.biUnion (fun i => misses (D i) H) := by
    ext x
    simp [misses,exists_and_right]
  have le := h.supply j H cl inc pr
  unfold Cover
  rw [← Nat.cast_sum]
  apply le_trans le
  rw [show available B P = D from rfl,eq]
  exact_mod_cast card_biUnion_le

end RotaHighGirth.Growing.Loss
