module
public import RotaHighGirth.GrowingSupply
public import RotaHighGirth.GrowingSavings
public import RotaHighGirth.GrowingBudget

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E I : Type*} [DecidableEq E] {M : Matroid E} {n k L J t : ℕ}
variable {D : Finset I} {p : I → E} {G H Y : Finset E} {S V : Fin n → Finset E}

/-- A physical column saves a deletion if the protected and virtual entries
still span with it after removing one of the indicated protected labels. -/
def Saves (M : Matroid E) (G S V Y : Finset E) : Prop :=
  ∃ x ∈ Y ∩ G, M.Spanning (↑(G.erase x ∪ S ∪ V) : Set E)

theorem protectedTest (rk : M.eRank = n) (g : G ⊆ H) (v : ∀ j, V j ⊆ H)
    (span : ∀ j, M.Spanning (↑(G ∪ S j ∪ V j) : Set E))
    (virtual : (∑ j, (V j ∩ Y).card) ≤ supply D p (Y \ G))
    (hits : n*(Y ∩ G).card ≤ supply D p (Y ∩ G) +
      (univ.filter fun j => Saves M G (S j) (V j) Y).card) :
    (∑ j, (n - rank M ((H \ Y) ∪ S j))) ≤ supply D p Y := by
  have step (j : Fin n) :
      n - rank M ((H \ Y) ∪ S j) + (if Saves M G (S j) (V j) Y then 1 else 0)
        ≤ (Y ∩ G).card + (V j ∩ Y).card := by
    split
    · next yes => exact smallSaving rk g (v j) yes
    · rw [Nat.add_zero]
      exact smallDeletion rk g (v j) (span j)
  have all := sum_le_sum (s := univ) (fun j _ => step j)
  rw [sum_add_distrib,sum_add_distrib,← card_filter,sum_const,card_univ,Fintype.card_fin,
    Nat.nsmul_eq_mul] at all
  have := splitSupply D p Y G
  omega

variable [DecidableEq I] {r i : Fin n → ℕ} {δ z₀ zI : ℝ}

/-- Part I.6. The inputs specify a placement on the exceptional rows, the
counts guaranteed by the earlier steps, and the copies still available.
The output is a partition of those copies into column completions.
No rank-test premise is required. -/
theorem completeColumns (rk : M.eRank = n) (hg : Girth M n k)
    (ground : ∀ j, (↑(H ∪ S j) : Set E) ⊆ M.E) (ind : ∀ j, M.Indep (S j))
    (labels : D.image p ⊆ H) (size : D.card = ∑ j, (n - (S j).card))
    (g : G ⊆ H) (v : ∀ j, V j ⊆ H)
    (span : ∀ j, M.Spanning (↑(G ∪ S j ∪ V j) : Set E))
    (virtual : ∀ Y ⊆ H, (∑ j, (V j ∩ Y).card) ≤ supply D p (Y \ G))
    (hits : ∀ Y ⊆ H, Y.card ≤ 2*k → n*(Y ∩ G).card ≤ supply D p (Y ∩ G) +
      (univ.filter fun j => Saves M G (S j) (V j) Y).card)
    (extra : ∀ j, (H ∪ S j).card = n + (r j + i j))
    (placed : ∀ j, (H ∩ S j).card ≤ t)
    (budget : Budget k L J t δ z₀ zI (fun j => r j) (fun j => i j))
    (lower : ∀ X ⊆ H, (1-δ-(t:ℝ)/n)*n*X.card ≤ supply D p X)
    (upper : ∀ X ⊆ H, supply D p X + ∑ j, (X ∩ S j).card ≤ n*X.card) :
    ∃ Q : Fin n → Finset I, Partition D Q ∧ ∀ j, Set.InjOn p (Q j) ∧
      Disjoint ((Q j).image p) (S j) ∧ M.IsBase (↑((Q j).image p ∪ S j) : Set E) := by
  apply allocate rk ind D p labels size
  intro Y sub
  by_cases small : Y.card ≤ 2*k
  · exact protectedTest rk g v span (virtual Y sub) (hits Y sub small)
  by_cases mid : Y.card ≤ k+L+J+t
  · apply Budget.partition (r := r) (i := i) (y := Y.card) budget (by omega) mid _ (lower Y sub)
    intro j
    exact middleDeletion hg (ground j) sub (extra j).ge
  apply independentTest rk ind labels sub size (upper _ sdiff_subset)
  intro j
  have a : r j ≤ L := by exact_mod_cast (budget.rb j).2
  have b : i j ≤ J := by exact_mod_cast (budget.ib j).2
  have c : (Y ∩ S j).card ≤ t :=
    (card_le_card (inter_subset_inter sub (Subset.refl _))).trans (placed j)
  exact (largeDeletion hg (ground j) sub (extra j).le (by omega)).1

end RotaHighGirth.Growing
