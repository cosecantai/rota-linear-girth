module
public import RotaHighGirth.ERepairFamily

/-! Active supply at the terminal width. Instead of pairing rows, grow a
union of retained row sets. Each new row must increase the union enough
to pay for the additional alternatives on which the row is inactive. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

variable {F : Finset E} {U : Fin n → Grid n E}

omit [DecidableEq E] in
theorem rowCharge (R : Fin n → Finset (Fin n))
    (bound : ∑ i, (R i).card ≤ 2*k*k) (f : Fin n → ℕ)
    (many : 4*k*n < ∑ i, f i) (pos : 0 < k) :
    ∃ i, 2*n*(R i).card < k*f i := by
  by_contra! bad
  have q := sum_le_sum (s:=univ) fun i _ => bad i
  rw [← mul_sum,← mul_sum] at q
  linarith [Nat.mul_lt_mul_of_pos_left many pos,Nat.mul_le_mul_left (2*n) bound]

theorem retainedUnion (R : Fin n → Finset (Fin n))
    (size : ∀ i, (S i).card ≤ n) (bound : ∑ i, (R i).card ≤ 2*k*k)
    (pos : 0 < k) (_hn : 0 < n)
    (thin : ∀ A : Finset (Fin n), (A.biUnion R).card < k → (A.biUnion S).card ≤ n) :
    ∃ J : Finset E, J.card ≤ n ∧ (∑ i, (S i \ J).card) ≤ 4*k*n := by
  let good := fun A : Finset (Fin n) =>
    (A.biUnion R).card < k ∧ 2*n*(A.biUnion R).card ≤ k*(A.biUnion S).card
  obtain ⟨A,hA,best⟩ := exists_max_image (univ.filter good) (fun A => (A.biUnion S).card)
    ⟨∅,mem_filter.mpr ⟨mem_univ _,by simp [good,pos]⟩⟩
  obtain ⟨a,b⟩ := (mem_filter.mp hA).2
  have small := thin A a
  refine ⟨A.biUnion S,small,?_⟩
  by_contra! many
  obtain ⟨i,h⟩ := rowCharge R bound _ many pos
  have sz := card_sdiff_add_card_inter (S i) (A.biUnion S)
  have add := card_union_add_card_inter (S i) (A.biUnion S)
  have eq : (insert i A).biUnion S = S i ∪ A.biUnion S := by rw [biUnion_insert]
  have more : 2*n*((insert i A).biUnion R).card < k*((insert i A).biUnion S).card := by
    rw [biUnion_insert,eq]
    have eq' : (S i ∪ A.biUnion S).card = (S i \ A.biUnion S).card + (A.biUnion S).card := by omega
    rw [eq',mul_add]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left _ (card_union_le ..))
    rw [mul_add]
    exact Nat.add_lt_add_of_lt_of_le h b
  have few : ((insert i A).biUnion R).card < k := by
    have le : ((insert i A).biUnion S).card ≤ 2*n := by
      rw [eq]
      have := size i
      have := card_union_le (S i) (A.biUnion S)
      omega
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (2*n))
    exact more.trans_le ((Nat.mul_le_mul_left k le).trans_eq (mul_comm ..))
  have le := best (insert i A) (mem_filter.mpr ⟨mem_univ _,few,more.le⟩)
  simp only [eq] at le
  have nz : 0 < (S i \ A.biUnion S).card :=
    Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) h)
  omega

theorem activeSupply (sup : ExteriorSupply M B O L k P c X F S)
    (hg : Girth M n k) (rows : ∀ i, M.IsBase (B i)) (rk : M.eRank = n)
    (sep : Separated M I U X) (size : I.card = 2*k)
    (pos : 0 < k) (large : P*(2*k)+4*k ≤ c)
    (proper : ∀ i ∈ I, Proper B (U i))
    (deficient : ∀ i ∈ I, rank M (cols (U i) X) < n) :
    P*n*(2*k) ≤ ∑ i, ((S i).filter fun x =>
      ∃ j ∈ I, x ∉ M.closure (cols (U j) X) ∧
        ¬Essential M (cols (U j) X) (U j X i)).card := by
  let active := fun i x => ∃ j ∈ I, x ∉ M.closure (cols (U j) X) ∧
        ¬Essential M (cols (U j) X) (U j X i)
  let Y := fun i => (S i).filter fun x => ¬active i x
  let R := fun i => I.filter fun j => Essential M (cols (U j) X) (U j X i)
  have total : ∑ i, (R i).card ≤ 2*k*k := by
    unfold R
    rw [countEdges]
    apply le_trans (sum_le_sum (s:=I) (fun j hj => (inactiveBound hg (proper j hj)
      rows (deficient j hj)).le))
    rw [sum_const,smul_eq_mul,size]
  have sub (i) : Y i ⊆ B i :=
    (filter_subset ..).trans ((sup.inside i).trans inter_subset_left)
  have short (i) : (Y i).card ≤ n :=
    (card_le_card (sub i)).trans_eq (baseSize rk (rows i))
  have thin (A : Finset (Fin n)) (small : (A.biUnion R).card < k) : (A.biUnion Y).card ≤ n := by
    let J := I \ A.biUnion R
    have wide : k < J.card := by
      have h : I.card ≤ J.card + (A.biUnion R).card := card_le_card_sdiff_add_card
      omega
    have g : (↑(A.biUnion Y) : Set E) ⊆ M.E := by
      intro x hx
      obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
      exact (rows i).subset_ground (sub i h)
    have pay := sep J sdiff_subset (A.biUnion Y) (by
      intro j hj x hx
      obtain ⟨inI,out⟩ := mem_sdiff.mp hj
      obtain ⟨i,hi,mem⟩ := mem_biUnion.mp hx
      by_contra miss
      exact (mem_filter.mp mem).2 ⟨j,inI,miss,fun e =>
        out (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨inI,e⟩⟩)⟩)
    exact lowCard hg g (by omega)
  have npos : 0 < n := by
    have := card_le_univ I
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨J,sz,ok⟩ := retainedUnion R short total pos npos thin
  have per (i) (_ : i ∈ univ) :
      (S i \ J).card ≤ ((S i).filter (active i)).card + (Y i \ J).card := by
    apply le_trans _ (card_union_le ..)
    apply card_le_card
    intro x hx
    obtain ⟨a,b⟩ := mem_sdiff.mp hx
    by_cases yes : active i x
    · exact mem_union_left _ (mem_filter.mpr ⟨a,yes⟩)
    exact mem_union_right _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨a,yes⟩,b⟩)
  have h := (sup.spread J sz).trans (sum_le_sum per)
  rw [sum_add_distrib] at h
  have a := Nat.mul_le_mul_right n large
  rw [add_mul,mul_right_comm P] at a
  change P*n*(2*k) ≤ ∑ i, ((S i).filter (active i)).card
  omega

end RotaHighGirth.Growing.ESpread
