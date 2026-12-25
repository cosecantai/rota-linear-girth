module
public import RotaHighGirth.GrowingRegular
public import RotaHighGirth.GrowingExceptionalBudget
public import RotaHighGirth.GrowingExceptionalInput
public import RotaHighGirth.GrowingFinishRows
public import RotaHighGirth.GrowingAssembly
public import RotaHighGirth.GrowingNearProject

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H T W G Y : Finset E} {X : Finset (Fin n)} {i₀ : Fin n} {b : ℕ}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

open RotaSmallExcess

theorem Reservation.enlarge (p : Reservation M B G O L)
    (rows : ∀ i, M.IsBase (B i)) (gH : (H : Set E) ⊆ M.E) (sub : G ⊆ H)
    {O₁ : Fin n → Fin n → E} {L₁ : Fin n → Finset (Fin n)} {V : Fin n → Finset E}
    (a : PartialRows B R S O₁ L₁) (v : ∀ j, V j ⊆ H)
    (cover : ∀ j, (L j).image (O j) ⊆ S j ∪ V j) (j : Fin n) :
    M.Spanning ((G : Set E) ∪ ↑(S j ∪ V j)) := by
  have gG := (coe_subset.mpr sub).trans gH
  refine (p.span gG j).superset
    (Set.union_subset_union Set.Subset.rfl (coe_subset.mpr (cover j))) ?_
  rw [coe_union]
  exact Set.union_subset gG (Set.union_subset (a.ground rows j) ((coe_subset.mpr (v j)).trans gH))

set_option maxHeartbeats 1300000 in
/-- In the case of a distant row the projected reservations, exceptional
permutation, and completion together give actual basis columns. -/
theorem ExceptionalData.full (h : ExceptionalData M B H T W Y X i₀ k b)
    (ext : TriangleThreshold N) (large : 2*N ≤ n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k) :
    Full M B := by
  have sizes (i : Fin n) := baseSize rk (rows i)
  have pos := h.pos
  have ka := h.deficitBound
  have thin := h.thin
  have nn := h.large
  have count := h.few
  have ba : b ≤ b*(k+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  obtain ⟨many,room,pool⟩ := h.projectRoom
  have gW := (coe_subset.mpr h.pool).trans (rows i₀).subset_ground
  obtain ⟨G,D,sub,few,bd,drop,base,ds,yd,choose⟩ :=
    markedProjection (q := 100*(100*b)+1000*b) rk hg h.ground gW h.outside
      (by omega) many room (rows i₀) h.base h.inside h.free
  have width := h.width bd
  have gG := (coe_subset.mpr sub).trans h.ground
  obtain ⟨O,L,p,keepD⟩ := reserveExact rk rows gG (Subset.refl G) (by omega) i₀ base ds
  have kept := yd.trans keepD
  have exactD : (taken L i₀).image (fun j => O j i₀) = D := by
    symm
    apply eq_of_subset_of_card_le keepD
    exact card_image_le.trans_eq ((p.rowSize i₀).trans (baseSize (projectionRank rk gG) base).symm)
  obtain ⟨L₁,O₁,S,I,a,col,row,cover,eq,ic,isum⟩ := h.prepare sizes p sub width
  let V := virtual H X O L
  let U := W \ (taken L i₀).image (fun j => O j i₀)
  have loss := p.loss rk h.ground drop i₀ h.base kept h.free
  have prod : U.card + (W ∩ (taken L i₀).image (fun j => O j i₀)).card = W.card :=
    card_sdiff_add_card_inter _ _
  have sized : 2*G.card*U.card ≤ 2^(100*b) :=
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 (card_le_card sub))
      (card_le_card (show U ⊆ W from sdiff_subset))).trans (h.tests sizes)
  have truePool : W \ D = U := by unfold U; rw [exactD]
  rw [truePool] at choose
  have us : U ⊆ freeRows B H T X O L i₀ := by
    intro x hx
    obtain ⟨hw,hn⟩ := mem_sdiff.mp hx
    exact freeRows_mem.mpr ⟨h.pool hw,disjoint_right.mp h.noInter hw,Or.inr hn⟩
  have space (i : Fin n) : n-rank M G+T.card+n/100+3*X.card+2 ≤
      (freeRows B H T X O L i).card := by
    have := row i
    have := a.sizes i
    omega
  have v (j : Fin n) : V j ⊆ H := virtualSub j
  obtain ⟨L₂,O₂,S₂,c,more,inc,slots,π,inj,hit,wins⟩ := a.special
    (q := 100*b) (k := k) (c := 1000*b) i₀ V col (h.freeLow a i₀)
    (by have := space i₀; omega) us
    (fun x hx => (a.lockedFrequency x).trans (h.low x (mem_sdiff.mp hx).1)) (by omega)
    (p.enlarge rows h.ground sub a v cover)
    (fun A P phys blocked can span => arrangeExceptional (by omega) (by omega) sized rfl
      ((coe_subset.mpr sdiff_subset).trans gW) phys blocked can span choose)
  have low (i : Fin n) (x : E) (hx : x ∈ freeRows B H T X O L i) :
      freq S₂ x ≤ n/100+X.card+1 := by
    have le : freq (freeRows B H T X O L) x ≤
        freq (fun j => if j = i₀ then ∅ else freeRows B H T X O L j) x + 1 := by
      simpa only [card_singleton] using
        (freqLoss (B := freeRows B H T X O L) (e := x) (X := {i₀})
          (R := fun j => if j = i₀ then ∅ else freeRows B H T X O L j)
          (fun j hj => by simp only [mem_singleton] at hj; simp [hj]))
    have := a.frequencies x
    have := c.frequencies x
    have := h.freeLow a i x hx
    omega
  obtain ⟨L₃,O₃,S₃,f,sup,cap⟩ := h.rest c
    (fun j => (inc j).trans (Nat.add_le_add (col j) le_rfl)) low space
  have all (j : Fin n) : S j ⊆ S₃ j := (more j).trans (sup j)
  have added (j : Fin n) : (S₃ j).card ≤ (S j).card + (X.card +
      (8*sparseTotal B H T O L/n+1)) := by
    have := cap j
    have := inc j
    omega
  have dense := h.density sizes (S := S₃) (fun j => by
    have := h.cap sizes p sub width
    have := col j
    have := added j
    omega)
  obtain ⟨Q,eqQ,qc,qs⟩ := a.extraCounts f all added
  obtain ⟨l,z₀,zI,budget⟩ := h.budget rk sizes p sub few drop width kept Q I qs isum qc ic
  have span (j : Fin n) : M.Spanning (↑(G ∪ S₃ j ∪ V j) : Set E) := by
    rw [union_assoc,coe_union]
    exact p.enlarge rows h.ground sub f v
      (fun l => (cover l).trans (union_subset_union (all l) (Subset.refl _))) j
  have held (u : Fin U.card) : insert (π u : E) (↑(S (slots u) ∪ V (slots u)) : Set E) ⊆
      (↑(S₃ (slots u) ∪ V (slots u)) : Set E) :=
    Set.insert_subset (mem_union_left _ (sup _ (hit u)))
      (coe_subset.mpr (union_subset_union (all _) (Subset.refl _)))
  obtain ⟨F,pg,bases,_⟩ := f.afterPermutation
    (r := fun j => projectedExcess H O L j + Q j) (a := I)
    ext large rk rows hg (by omega) dense h.ground wins slots inj held h.save sub v span
    (fun j => p.virtualDisjoint j) (fun e _ => p.virtualFreq sizes e)
    (fun j => by rw [eqQ,eq]; omega) f.lockedInside budget
    (h.lowerSupply (fun _ he => regularLoss B X he))
  exact ⟨F,pg,bases⟩

end RotaHighGirth.Growing
