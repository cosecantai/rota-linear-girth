module
public import RotaHighGirth.LossDecrease

/-! The rank-loss theorem for arbitrary matroids on indexed occurrences. Only the eventual rank bound is asserted. -/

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

variable {O D : Fin n → Fin n → E} {a : ℝ} {i : Fin n}

theorem complete (h : Frozen M B P k a) (bounds : Bounds n k a (block a))
    (q : Scale n k (block a) L) (r : Owner B row) (law : Law M (univ.biUnion B) n k)
    (initial : Filled B P D) (clear : Clear M B P D a (block a))
    (supply : Abundant M B P D a (block a)) :
    ∃ O, Filled B P O ∧ ∀ j, M.IsBase (whole B P O j) := by
  have beginState := startState h bounds r law initial clear
  let cost (v : ℕ) := ∃ O V c, State M B P k (block a) D O V c ∧
    gridScore M B P O (block a) L V c = v
  have ex : ∃ v, cost v := ⟨_,_,_,_,beginState,rfl⟩
  obtain ⟨O,V,c,u,eq⟩ := Nat.find_spec ex
  have small : 2*gridScore M B P O (block a) L V c ≤ 3*block a*n :=
    (Nat.mul_le_mul_left 2 (eq.trans_le (Nat.find_min' ex ⟨_,_,_,beginState,rfl⟩))).trans
      (startScore h q r law initial)
  have minimal : ¬lower M B P k (block a) L D O V c := by
    rintro ⟨Z,W,d,v,lt⟩
    exact lt.not_ge (eq.trans_le (Nat.find_min' ex ⟨Z,W,d,v,rfl⟩))
  refine ⟨O,u.fill,fun j => ?_⟩
  have full : rank M (whole B P O j) = n := by
    refine le_antisymm (rankBound law.rk _) (le_of_not_gt ?_)
    intro low
    apply minimal
    rcases le_total (barred c (block a)).card (block a) with ok | high
    · exact u.path q h r law ok _ low
    exact u.reset q h bounds r law initial supply small high
  have size := (u.fill.arena h r law).size j
  have ind := rank_indep.mp (full.trans size.symm)
  exact ind.isBase_of_eRk_ge (Finset.finite_toSet _) (by rw [law.rk,← rankCast,full])

theorem square (h : Frozen M B P k a) (r : Owner B row)
    (law : Law M (univ.biUnion B) n k) (fill : Filled B P O)
    (bases : ∀ j, M.IsBase (whole B P O j)) :
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  have arena := fill.arena h r law
  have find (j i : Fin n) : ∃ x ∈ B i, x ∈ whole B P O j := by
    by_cases zero : (P j ∩ B i).card = 0
    · have v : i ∈ vacant B P j := mem_filter.mpr ⟨mem_univ _,zero⟩
      exact ⟨O j i,(mem_sdiff.mp (fill.inRow v)).1,mem_union_right _ (mem_image_of_mem _ v)⟩
    obtain ⟨x,hx⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
    exact ⟨x,(mem_inter.mp hx).2,mem_union_left _ (mem_inter.mp hx).1⟩
  choose F rows cols using find
  refine ⟨F,?_,?_⟩
  · intro i
    have inj : Function.Injective (fun j => F j i) := by
      intro j l e
      change F j i = F l i at e
      by_contra ne
      exact disjoint_left.mp (arena.sep j l ne) (cols j i) (e.symm ▸ cols l i)
    refine ⟨inj,eq_of_subset_of_card_le (image_subset_iff.mpr (fun j _ => rows j i)) ?_⟩
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,h.rows]
  intro j
  have inj : Function.Injective (F j) := by
    intro i l e
    exact (r i _ (rows j i)).symm.trans ((congrArg row e).trans (r l _ (rows j l)))
  have eq : univ.image (F j) = whole B P O j := by
    refine eq_of_subset_of_card_le (image_subset_iff.mpr (fun i _ => cols j i)) ?_
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,arena.size]
  exact ⟨inj,eq.symm ▸ bases j⟩

theorem rankLossGrid (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (loss : ∀ A ⊆ univ.biUnion B, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A)
    (pos : 1 ≤ k) (large : 10^6*k^2 ≤ n)
    (high : Real.exp (2*10^8) ≤ Real.log n) :
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  have big := thresholdBig high
  have bounds := parameters pos large big
  have np : 0 < n := by have := bounds.large; omega
  obtain ⟨P,D,h,init,clear,supply⟩ := initialGrid rk rows sep loss pos large big
  obtain ⟨row,owner⟩ := h.owner np
  have law := h.law rk rows np
  obtain ⟨O,f,bases⟩ := complete h bounds (eventualScale pos large high) owner law init clear supply
  exact square h owner law f bases

open Filter

theorem uniformRankLossGrid :
    ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, 1 ≤ k → 10^6*k^2 ≤ n →
    ∀ {E : Type*} [DecidableEq E] (M : Matroid E) (B : Fin n → Finset E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) →
    (∀ A ⊆ univ.biUnion B, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A) →
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  have logs : ∀ᶠ n : ℕ in atTop, Real.exp (2*10^8) ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨N,big⟩ := eventually_atTop.1 logs
  exact ⟨N,fun n hn k pos size _ _ M B rk rows dis loss =>
    rankLossGrid rk rows dis loss pos size (big n hn)⟩

end RotaHighGirth.Growing.Loss
