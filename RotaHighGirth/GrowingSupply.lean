module
public import RotaHighGirth.GrowingAllocation

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E I : Type*} [DecidableEq E] {M : Matroid E} {n : ℕ}
variable {D : Finset I} {p : I → E} {G H Y : Finset E} {S : Fin n → Finset E}

theorem splitSupply (D : Finset I) (p : I → E) (Y G : Finset E) :
    supply D p (Y ∩ G) + supply D p (Y \ G) = supply D p Y := by
  have h := card_filter_add_card_filter_not (s := D.filter fun i => p i ∈ Y)
    (fun i => p i ∈ G)
  simpa only [supply,filter_filter,mem_inter,mem_sdiff] using h

theorem complementSupply [DecidableEq I] (labels : D.image p ⊆ H) (sub : Y ⊆ H) :
    supply D p Y + supply D p (H \ Y) = D.card := by
  have h := splitSupply D p H Y
  rw [inter_eq_right.mpr sub] at h
  have all : D.filter (fun i => p i ∈ H) = D :=
    filter_true_of_mem (fun i hi => labels (mem_image_of_mem _ hi))
  simpa only [supply,all] using h

/-- Where girth forces independence, sum the rank contributions of all
surviving labels. Entries already present in a column are counted only once. -/
theorem independentTest [DecidableEq I] (rk : M.eRank = n)
    (ind : ∀ j, M.Indep (S j)) (labels : D.image p ⊆ H) (sub : Y ⊆ H)
    (size : D.card = ∑ j, (n - (S j).card))
    (upper : supply D p (H \ Y) + ∑ j, ((H \ Y) ∩ S j).card ≤ n*(H \ Y).card)
    (free : ∀ j, M.Indep (↑((H \ Y) ∪ S j) : Set E)) :
    (∑ j, (n - rank M ((H \ Y) ∪ S j))) ≤ supply D p Y := by
  have row (j : Fin n) :
      n - rank M ((H \ Y) ∪ S j) + (H \ Y).card =
        (n - (S j).card) + ((H \ Y) ∩ S j).card := by
    have h := rankBound rk ((H \ Y) ∪ S j)
    have low := rankBound rk (S j)
    rw [rank_indep.mpr (ind j)] at low
    rw [rank_indep.mpr (free j)] at h ⊢
    have := card_union_add_card_inter (H \ Y) (S j)
    omega
  have sum := sum_congr (s₁ := univ) rfl (fun j _ => row j)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul,← size] at sum
  have := complementSupply labels sub
  omega

end RotaHighGirth.Growing
