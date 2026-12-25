module
public import RotaHighGirth.LossRefillSupply

/-! Re-establish clearance on an exhausted block and four reservoir blocks without changing any column outside their union. -/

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
variable {Q V : Finset (Fin n)} {K : Set E}

def localTest (h : Frozen M B P k a) (bounds : Bounds n k a b)
    (params : Params M (restricted B P O Q) (5*b) k b a)
    (f : Filled B P O) (r : Owner B row)
    (initial : Filled B P D) (supply : Abundant M B P D a b)
    (sub : V ⊆ Q) (size : V.card = 4*b)
    (many : ∀ i, 3*b ≤ (V ∩ columns B P i).card)
    (changes : ∀ j ∈ V, (whole B P D j \ whole B P O j).card ≤ b)
    (j : Q) (i : Fin n) : Test M (restricted B P O Q) (5*b) k a where
  U := available B P i
  G := P j
  L := others B P j i
  b := O j
  big := h.big i
  len := by have := h.len bounds j i; have := bounds.thin; omega
  nodup := nodup_toList _
  init := fun u hu => (f.memPool Q (mem_of_mem_erase (mem_toList.mp hu))).mpr j.property
  dis := by
    rw [combinedMap]
    apply disjoint_left.mpr
    intro z hz hv
    obtain ⟨u,hu,hzu⟩ := mem_biUnion.mp hv
    have ne : u ≠ i := (mem_erase.mp (mem_toList.mp (List.mem_toFinset.mp hu))).1
    exact disjoint_left.mp (h.sep i u ne.symm) (mem_sdiff.mp hz).1
      (mem_sdiff.mp (f.subpool _ _ hzu)).1
  loss := by
    intro A sc sz
    rw [combinedMap] at sc
    apply h.loss _ (sc.trans _) sz
    apply union_subset
    · exact sdiff_subset.trans (subset_biUnion_of_mem B (mem_univ i))
    exact biUnion_subset.mpr fun u _ =>
      (f.subpool _ _).trans (sdiff_subset.trans (subset_biUnion_of_mem B (mem_univ u)))
  supply := fun K cl inc pr => refillSupply h bounds params j i
    (jointSupply r initial supply f sub size many changes j cl inc pr)

theorem refresh (h : Frozen M B P k a) (bounds : Bounds n k a (block a))
    (q : Scale n k (block a) L) (rk : M.eRank = n)
    (f : Filled B P O) (r : Owner B row)
    (initial : Filled B P D) (supply : Abundant M B P D a (block a))
    (sub : V ⊆ Q) (size : V.card = 4*block a) (sz : Q.card = 5*block a)
    (many : ∀ i, 3*block a ≤ (V ∩ columns B P i).card)
    (changes : ∀ j ∈ V, (whole B P D j \ whole B P O j).card ≤ block a) :
    ∃ Z, Filled B P Z ∧
      (∀ j ∉ Q, whole B P Z j = whole B P O j) ∧
      ∀ j ∈ Q, control M B P (whole B P Z) (block a) j 0 := by
  have enough (i) : 3*block a ≤ (Q ∩ columns B P i).card :=
    (many i).trans (card_le_card (inter_subset_inter_right sub))
  have params := f.poolParams h bounds q rk sz enough
  let tests (p : Q × Fin n) := localTest h bounds params f r initial supply
    sub size many changes p.1 p.2
  have small : (Fintype.card (Q × Fin n):ℝ) ≤ (n:ℝ)^2 := by
    simp only [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,sq]
    exact_mod_cast Nat.mul_le_mul_right n ((card_le_univ Q).trans_eq (Fintype.card_fin n))
  have risk := bounds.risk _ small
  obtain ⟨σ,clear⟩ := simultaneous params tests
    (lt_of_le_of_lt (le_add_of_nonneg_right (by positivity)) risk)
  have g := f.reshuffle σ
  refine ⟨shuffled O σ,g,fun _ out => f.shuffleAway σ out,?_⟩
  intro j hj
  exact startControl g r (le_trans zero_le_one (bounds.log.trans bounds.big)) j
    (fun i => clear (⟨j,hj⟩,i))

end RotaHighGirth.Growing.Loss
