module

public import RotaHighGirth.GrowingPermutation

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E I : Type*} [DecidableEq E] {M : Matroid E} {q k s b n : ℕ}
variable {G H W : Finset E} {A : Fin s → Set E} {P : Fin s → Finset E}

/-- Uniform statement of the projection and permutation stages. Choose G
before the column data, then allow any later eligible slots and fixed labels.
Here b bounds the number of forbidden slots for one exceptional label. -/
theorem projectAndArrange (rk : M.eRank = n) (hg : Girth M n k)
    (gH : (H : Set E) ⊆ M.E) (gW : (W : Set E) ⊆ M.E) (disj : Disjoint H W)
    (hq : 1 ≤ q) (kq : k ≤ 100*q+b) (few : 2*H.card*W.card ≤ 2^q)
    (many : 6*(100*q+b)*k < W.card) (large : n+3*k+6*(100*q+b)*k ≤ H.card+W.card) :
    ∃ G : Finset E, G ⊆ H ∧ (H \ G).card ≤ k ∧
      (n : ℕ∞) ≤ M.eRk G + (((n - H.card) + 2*k : ℕ) : ℕ∞) ∧
      M.eRk H ≤ M.eRk G + k ∧
      ∀ {s : ℕ} (U : Finset E) (A : Fin s → Set E) (P : Fin s → Finset E),
      1 ≤ s → U ⊆ W → (W \ U).card ≤ k → U.card = s →
      (∀ i, (P i : Set E) ⊆ A i) →
      (∀ w ∈ U, (univ.filter fun j => w ∈ P j).card ≤ b) →
      (∀ i, 100*q*(2*k)+b ≤ (U \ P i).card) →
      (∀ i, M.Spanning ((G : Set E) ∪ A i)) →
      ∃ π : Fin s ≃ ↥U, legal P π ∧ ∀ Z ⊆ G, Z.card ≤ 2*k →
        q*Z.card ≤ (scored (success M G Z U A) π).card := by
  obtain ⟨G,g,loss,rank,drop,choices⟩ :=
    exceptionalProjection rk hg gH gW disj kq many large
  refine ⟨G,g,loss,rank,drop,?_⟩
  intro s U A P hs sub cost size phys blocked room span
  have few' : 2*G.card*s ≤ 2^q :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (card_le_card g))
      (size.symm.trans_le (card_le_card sub))).trans few
  apply arrangeExceptional hq hs few' size ((coe_subset.mpr sub).trans gW)
    phys blocked room span
  exact fun C hc Z hz ne lim => choices C hc Z hz ne lim U cost

variable [DecidableEq I] {L J t : ℕ} {D : Finset I} {p : I → E}
variable {S V : Fin n → Finset E} {r i : Fin n → ℕ} {δ z₀ zI : ℝ}

/-- After placing the exceptional row, later physical and virtual column
entries may be any supersets satisfying the size and multiplicity bounds.
The small deletion test follows from the permutation guarantee. -/
theorem completeAfterPermutation {π : Fin s ≃ ↥W}
    (wins : ∀ Z ⊆ G, Z.card ≤ 2*k → q*Z.card ≤ (scored (success M G Z W A) π).card)
    (slots : Fin s → Fin n) (inj : Function.Injective slots)
    (held : ∀ u, insert (π u : E) (A u) ⊆ (↑(S (slots u) ∪ V (slots u)) : Set E))
    (saving : (δ+(t:ℝ)/n)*n ≤ q)
    (rk : M.eRank = n) (hg : Girth M n k)
    (ground : ∀ j, (↑(H ∪ S j) : Set E) ⊆ M.E) (ind : ∀ j, M.Indep (S j))
    (labels : D.image p ⊆ H) (size : D.card = ∑ j, (n - (S j).card))
    (g : G ⊆ H) (v : ∀ j, V j ⊆ H)
    (span : ∀ j, M.Spanning (↑(G ∪ S j ∪ V j) : Set E))
    (virtual : ∀ Y ⊆ H, (∑ j, (V j ∩ Y).card) ≤ supply D p (Y \ G))
    (extra : ∀ j, (H ∪ S j).card = n + (r j + i j))
    (placed : ∀ j, (H ∩ S j).card ≤ t)
    (budget : Budget k L J t δ z₀ zI (fun j => r j) (fun j => i j))
    (lower : ∀ X ⊆ H, (1-δ-(t:ℝ)/n)*n*X.card ≤ supply D p X)
    (upper : ∀ X ⊆ H, supply D p X + ∑ j, (X ∩ S j).card ≤ n*X.card) :
    ∃ Q : Fin n → Finset I, Partition D Q ∧ ∀ j, Set.InjOn p (Q j) ∧
      Disjoint ((Q j).image p) (S j) ∧ M.IsBase (↑((Q j).image p ∪ S j) : Set E) := by
  apply completeColumns rk hg ground ind labels size g v span virtual _
    extra placed budget lower upper
  have copies (Z : Finset E) (hz : Z ⊆ G) : n*Z.card ≤ supply D p Z + q*Z.card := by
    have a := lower Z (hz.trans g)
    have d := mul_le_mul_of_nonneg_right saving (Nat.cast_nonneg Z.card)
    have h : (n:ℝ)*Z.card ≤ supply D p Z + (q:ℝ)*Z.card := by linarith only [a,d]
    exact_mod_cast h
  have gv (j : Fin n) : (↑(S j ∪ V j) : Set E) ⊆ M.E := by
    apply Set.Subset.trans _ (ground j)
    rw [union_comm]
    exact coe_subset.mpr (union_subset_union (v j) (Subset.refl _))
  exact fun Y _ small => enoughHits wins slots inj held gv copies Y small

end RotaHighGirth.Growing
