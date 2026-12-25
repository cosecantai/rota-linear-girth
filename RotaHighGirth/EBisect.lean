module
public import RotaHighGirth.GrowingRound

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset
open scoped Classical
variable {E : Type*} [DecidableEq E] {n h : ℕ} {B : Fin n → Finset E}

/-- Two distant rows force omissions from every possible reference set. -/
theorem pairLoss {U V W : Finset E} (size : W.card ≤ U.card) :
    (V \ U).card ≤ (V \ W).card + (U \ W).card := by
  have sub : V \ U ⊆ (V \ W) ∪ (W \ U) := by
    intro x hx
    obtain ⟨mem,out⟩ := mem_sdiff.mp hx
    by_cases h : x ∈ W
    · exact mem_union_right _ (mem_sdiff.mpr ⟨h,out⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨mem,h⟩)
  have a := card_sdiff_add_card_inter W U
  rw [inter_comm] at a
  have b := card_sdiff_add_card_inter U W
  exact (card_le_card sub).trans ((card_union_le _ _).trans (by omega))

theorem distantRow (sizes : ∀ i, (B i).card = n)
    (spread : Request.SpreadRows B (100*h)) (hp : 0 < h) (wide : 100*h ≤ n)
    (D : Finset (Fin n)) (small : D.card ≤ 4*h) (i : Fin n) :
    ∃ j ∉ D, 50*h ≤ (B j \ B i).card := by
  by_contra! bad
  have le (j) (_ : j ∈ (univ : Finset (Fin n))) :
      (B j \ B i).card ≤ 50*h + if j ∈ D then n else 0 := by
    by_cases hj : j ∈ D
    · rw [ite_eq_left hj]
      exact (card_le_card sdiff_subset).trans ((sizes j).le.trans (by omega))
    rw [ite_eq_right hj]
    exact (bad j hj).le
  have b := (spread (B i) (sizes i).le).trans (sum_le_sum le)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,
    ← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul] at b
  nlinarith [Nat.mul_le_mul_right n small]

/-- Greedily reserve disjoint pairs, paying for each pair only once.
No probability estimate or rounding assumption enters this split. -/
theorem robustBlock (sizes : ∀ i, (B i).card = n)
    (spread : Request.SpreadRows B (100*h)) (hp : 0 < h) (wide : 100*h ≤ n)
    (D : Finset (Fin n)) (small : D.card ≤ 2*h) (a : ℕ) (le : a ≤ h) :
    ∃ A : Finset (Fin n), Disjoint A D ∧ A.card = 2*a ∧
      ∀ W : Finset E, W.card ≤ n → a*(50*h) ≤ ∑ i ∈ A, (B i \ W).card := by
  induction a with
  | zero => exact ⟨∅,by simp⟩
  | succ a ih =>
    obtain ⟨A,dis,sz,cost⟩ := ih (by omega)
    have used := card_union_le A D
    obtain ⟨i,hi⟩ := exists_mem_notMem_of_card_lt_card
      (show (A ∪ D).card < (univ : Finset (Fin n)).card by
        rw [card_univ,Fintype.card_fin];omega)
    have out : i ∉ A ∪ D := hi.2
    obtain ⟨j,hj,far⟩ := distantRow sizes spread hp wide (A ∪ D) (by omega) i
    have ne : i ≠ j := by
      rintro rfl
      simp at far
      omega
    have ia : i ∉ A := fun h => out (mem_union_left _ h)
    have ja : j ∉ A := fun h => hj (mem_union_left _ h)
    have ix : i ∉ D := fun h => out (mem_union_right _ h)
    have jx : j ∉ D := fun h => hj (mem_union_right _ h)
    refine ⟨insert i (insert j A),by simp [ix,jx,dis],?_,?_⟩
    · rw [card_insert_of_notMem (by simp [ne,ia]),card_insert_of_notMem ja];omega
    intro W hw
    rw [sum_insert (by simp [ne,ia]),sum_insert ja,Nat.succ_mul]
    have both := far.trans (pairLoss (hw.trans_eq (sizes i).symm))
    have := cost W hw
    omega

theorem bisectRows (sizes : ∀ i, (B i).card = n)
    (spread : Request.SpreadRows B (100*h)) (hp : 0 < h) (wide : 100*h ≤ n) :
    ∃ A : Finset (Fin n), n ≤ 3*A.card ∧ n ≤ 3*Aᶜ.card ∧
      (∀ W : Finset E, W.card ≤ n → h*(50*h) ≤ ∑ i ∈ A, (B i \ W).card) ∧
      (∀ W : Finset E, W.card ≤ n → h*(50*h) ≤ ∑ i ∈ Aᶜ, (B i \ W).card) := by
  obtain ⟨P,_,p,pl⟩ := robustBlock sizes spread hp wide ∅ (by simp) h le_rfl
  obtain ⟨Q,dis,q,ql⟩ := robustBlock sizes spread hp wide P p.le h le_rfl
  have sub : P ⊆ Qᶜ := by
    intro i hi
    exact mem_compl.mpr (fun h => disjoint_left.mp dis h hi)
  obtain ⟨A,pa,aq,sz⟩ := exists_subsuperset_card_eq sub (by omega : P.card ≤ n/2)
    (by rw [card_compl,Fintype.card_fin]; omega)
  have qa : Q ⊆ Aᶜ := by
    intro i hi
    exact mem_compl.mpr (fun h => mem_compl.mp (aq h) hi)
  exact ⟨A,by omega,by rw [card_compl,Fintype.card_fin];omega,
    fun W hw => (pl W hw).trans (sum_le_sum_of_subset pa),
    fun W hw => (ql W hw).trans (sum_le_sum_of_subset qa)⟩

end RotaHighGirth.Growing.ESpread
