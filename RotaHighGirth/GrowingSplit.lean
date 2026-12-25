module

public import RotaHighGirth.GrowingRare
public import RotaHighGirth.GrowingReserve

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open RotaSmallExcess

/-- There is no gap between the frequency ranges. The core and the protected occurrences
are chosen from the input, with no spanning assumption on H. -/
theorem splitFrequency {a c : ℕ} (ext : TriangleThreshold N) (large : 2*N ≤ n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (hk : 1 ≤ k) (width : 36*k ≤ n)
    (ground : (H : Set E) ⊆ M.E) (size : H.card = n+a)
    (tight : 100*a ≤ n) (room : 3*k+c ≤ 99*a) (limit : 100*(k+c) ≤ n)
    (often : ∀ e ∈ H, n-n/100 ≤ freq B e)
    (rare : ∀ e ∉ H, freq B e ≤ n - n/100)
    (few : ∀ i, (B i \ H).card ≤ n/100)
    (total : 5*(∑ i, (B i \ H).card) ≤ n*c) : Full M B := by
  obtain ⟨G,g,gr,loss⟩ := resilientCore rk hg ground size (by omega)
  obtain ⟨O,L,row,bounds,_,inj,sp⟩ := reserve rk rows hk width gr
  let V (j : Fin n) := (L j).image (O j)
  have sizes (i : Fin n) := baseSize rk (rows i)
  have marks := rowsFromMask sizes row inj
  obtain ⟨J,P,S,h₀,held,cap⟩ := placeRare sizes row inj bounds rare few total
  let R (i : Fin n) := B i ∩ H
  have h : PartialRows B R S P J := h₀
  have eq (e : E) (he : e ∈ H) : freq R e = freq B e := by simp [freq,R,he]
  have inside (i : Fin n) : R i ⊆ H := inter_subset_right
  have apart (j : Fin n) : Disjoint H (S j) := by
    apply disjoint_left.mpr
    intro e he hj
    have p := h.frequencies e
    rw [eq e he] at p
    have : 0 < freq S e := card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
    omega
  have long (i : Fin n) : n-n/100 ≤ (R i).card := by
    have count := card_sdiff_add_card_inter (B i) H
    rw [sizes] at count
    have := few i
    unfold R
    omega
  have pos : 0 < n := by omega
  have all : univ.filter (fun i => (R i).Nonempty) = univ :=
    filter_true_of_mem (fun i _ => card_pos.mp (by have := long i; omega))
  have high (x : E) (hx : x ∈ H) : n-n/100 ≤ freq R x := (often x hx).trans_eq (eq x hx).symm
  have dense : DenseRemainder R S H :=
    ⟨inside,by omega,by omega,by rw [all,card_univ,Fintype.card_fin]; omega,
      fun i _ => long i,fun j => by have := cap j; omega,high⟩
  have ind (j : Fin n) := smallIndep hg (h.ground rows j) (by have := cap j; omega)
  have avail (e : E) (he : e ∈ H) : freq V e ≤ freq R e :=
    (marks.lockedFrequency e).trans_eq (eq e he).symm
  have tests : ∀ Y ⊆ H, (∑ j, (n - rank M ((H \ Y) ∪ S j))) ≤ ∑ e ∈ Y, freq R e := by
    intro Y sub
    by_cases sm : Y.card ≤ 2*k
    · exact smallCoreTests rk g loss high sp held avail sub sm
    exact h.outsideSmall rk rows hg ground size (by omega : k + (k+c) ≤ 99*a)
      cap ind inside apart high Y sub sm
  obtain ⟨A,proper,base,_⟩ := h.finishTests ext large rk dense ind tests
  exact ⟨A,proper,base⟩

end RotaHighGirth.Growing
