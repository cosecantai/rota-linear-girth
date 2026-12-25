module

public import RotaHighGirth.GrowingFinishRows

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open RotaSmallExcess
variable {a c : ℕ}

/-- For all but the small deletions it suffices that the set of common
labels has a modest excess over the rank. Compare every column with the
same Y, then count the residual copies across the input rows. -/
theorem PartialRows.outsideSmall (h : PartialRows B R S O L)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (ground : (H : Set E) ⊆ M.E) (size : H.card = n+a)
    (room : k+c ≤ 99*a) (cap : ∀ j, (S j).card ≤ c)
    (ind : ∀ j, M.Indep (S j)) (inside : ∀ i, R i ⊆ H)
    (apart : ∀ j, Disjoint H (S j)) (often : ∀ e ∈ H, n-n/100 ≤ freq R e)
    (Y : Finset E) (sub : Y ⊆ H) (low : ¬ Y.card ≤ 2*k) :
    (∑ j, (n - rank M ((H \ Y) ∪ S j))) ≤ ∑ e ∈ Y, freq R e := by
  have ground' (j : Fin n) : (↑(H ∪ S j) : Set E) ⊆ M.E := by
    rw [coe_union]
    exact Set.union_subset ground (h.ground rows j)
  by_cases mid : Y.card ≤ k+a+c
  · have step (j : Fin n) (_ : j ∈ (univ : Finset (Fin n))) :
        100 * (n - rank M ((H \ Y) ∪ S j)) ≤ 99*Y.card := by
      have sz : n+a ≤ (H ∪ S j).card := size.symm.trans_le (card_le_card subset_union_left)
      have bd : n - rank M ((H \ Y) ∪ S j) ≤ max k (Y.card - a) :=
        middleDeletion hg (ground' j) sub sz
      omega
    have lhs := sum_le_sum step
    rw [← mul_sum,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at lhs
    have rhs := sum_le_sum (s := Y) (fun e he => often e (sub he))
    rw [sum_const,Nat.nsmul_eq_mul] at rhs
    nlinarith only [lhs,rhs,Nat.mul_le_mul_left Y.card (show 99*n ≤ 100*(n-n/100) by omega)]
  rw [← poolSupply]
  apply independentTest rk ind (poolLabels inside) sub h.poolSize (h.supplyUpper _)
  intro j
  have sz : (H ∪ S j).card ≤ n + (a+c) := by
    have := card_union_le H (S j)
    have := cap j
    omega
  have zero : (Y ∩ S j).card = 0 :=
    card_eq_zero.mpr (disjoint_iff_inter_eq_empty.mp ((apart j).mono_left sub))
  exact (largeDeletion hg (ground' j) sub sz (by omega)).1

/-- No restrictions on the total number of distinct low-frequency labels.
The small-deletion inequalities are tested on H alone before any placement. -/
theorem frequent (ext : TriangleThreshold N) (large : 2*N ≤ n) (pos : 0 < n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k) (width : 2*k ≤ n)
    (ground : (H : Set E) ⊆ M.E) (size : H.card = n+a)
    (tight : 100*a ≤ n) (room : k+c ≤ 99*a) (limit : 100*c ≤ n)
    (often : ∀ e ∈ H, n-n/100 ≤ freq B e)
    (rare : ∀ e ∉ H, freq B e ≤ n/100)
    (few : ∀ i, (B i \ H).card ≤ n/100)
    (total : 8*(∑ i, (B i \ H).card) ≤ n*c)
    (small : ∀ Y ⊆ H, Y.card ≤ 2*k → n*(n-rank M (H \ Y)) ≤ ∑ e ∈ Y, freq B e) :
    Full M B := by
  let zero : Fin n := ⟨0,pos⟩
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (B zero).card by rw [baseSize rk (rows zero)]; exact pos)
  let empty : Fin n → Finset (Fin n) := fun _ => ∅
  have start : PartialRows B B (fun _ => ∅) (fun _ _ => x) empty :=
    ⟨by simp [empty],by simp [empty],by simp [taken,empty],
      by simp [taken,empty,fun i => baseSize rk (rows i)],fun i => baseSize rk (rows i)⟩
  let T (i : Fin n) := B i \ H
  have space (i : Fin n) (_ : (T i).Nonempty) : (taken empty i).card + (T i).card ≤ n/10 := by
    simp [taken,empty,T]
    have := few i
    omega
  obtain ⟨L,O,S,partialGrid,_,_,_,maxS⟩ := start.placeSparse (T := T)
    (fun _ => sdiff_subset) (fun i e he => rare e (mem_sdiff.mp he).2) space total
  let R (i : Fin n) := B i \ T i
  have h : PartialRows B R S O L := partialGrid
  have inside (i : Fin n) : R i ⊆ H := by
    intro e he
    obtain ⟨ha,hb⟩ := mem_sdiff.mp he
    exact by_contra (fun hn => hb (mem_sdiff.mpr ⟨ha,hn⟩))
  have eq (e : E) (he : e ∈ H) : freq R e = freq B e := by
    simp [freq,R,T,he]
  have apart (j : Fin n) : Disjoint H (S j) := by
    apply disjoint_left.mpr
    intro e he hj
    have p := h.frequencies e
    rw [eq e he] at p
    have : 0 < freq S e := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    omega
  have cap (j : Fin n) : (S j).card ≤ c := by simpa using maxS j
  have long (i : Fin n) : n - n/100 ≤ (R i).card := by
    have cnt := card_sdiff_add_card_eq_card (show T i ⊆ B i from sdiff_subset)
    rw [baseSize rk (rows i)] at cnt
    have bound : (T i).card ≤ n/100 := few i
    unfold R
    omega
  have all : univ.filter (fun i => (R i).Nonempty) = univ :=
    filter_true_of_mem (fun i _ => card_pos.mp (by have := long i; omega))
  have high (x : E) (hx : x ∈ H) : n-n/100 ≤ freq R x := (often x hx).trans_eq (eq x hx).symm
  have dense : DenseRemainder R S H :=
    ⟨inside,by omega,by omega,by rw [all,card_univ,Fintype.card_fin]; omega,
      fun i _ => long i,fun j => by have := cap j; omega,high⟩
  have ind (j : Fin n) := smallIndep hg (h.ground rows j) (by have := cap j; omega)
  have tests : ∀ Y ⊆ H, (∑ j, (n - rank M ((H \ Y) ∪ S j))) ≤ ∑ e ∈ Y, freq R e := by
    intro Y sub
    by_cases low : Y.card ≤ 2*k
    · apply le_trans _ ((small Y sub low).trans_eq (sum_congr rfl (fun e he => (eq e (sub he)).symm)))
      have hi (j : Fin n) (_ : j ∈ (univ : Finset (Fin n))) :
          n - rank M ((H \ Y) ∪ S j) ≤ n - rank M (H \ Y) :=
        Nat.sub_le_sub_left (rankMono subset_union_left) _
      simpa only [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] using sum_le_sum hi
    exact h.outsideSmall rk rows hg ground size room cap ind inside apart high Y sub low
  obtain ⟨A,proper,base,_⟩ := h.finishTests ext large rk dense ind tests
  exact ⟨A,proper,base⟩

end RotaHighGirth.Growing
