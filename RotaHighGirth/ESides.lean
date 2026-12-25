module
public import RotaHighGirth.EChoose
public import RotaHighGirth.EBisect

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid RotaAllocation RotaRectangular RotaRectangular.Capacity Arrange
open scoped Classical
variable {E : Type*} [DecidableEq E] {n h m r q a : ℕ} {B : Fin n → Finset E}
  {ρ : Finset E → ℕ} {F : Finset E}
variable {D : Finset (Fin n)} {V : Fin n → Finset E} {b : ℕ}
variable [Fintype E] {P k c : ℕ} {side : Fin n → Bool}
  {W : Fin n → Finset E} {J : Bool → Finset E}


def group (side : Fin n → Bool) (z : Bool) := univ.filter fun i => side i = z

@[simp] theorem mem_group {z : Bool} {i : Fin n} : i ∈ group side z ↔ side i = z := by
  simp [group]

omit [Fintype E] in
theorem splitRows (sizes : ∀ i, (B i).card = n)
    (spread : Request.SpreadRows B (100*h)) (hp : 0 < h) (wide : 100*h ≤ n) :
    ∃ side : Fin n → Bool, ∀ z, n ≤ 3*(group side z).card ∧
      ∀ U : Finset E, U.card ≤ n → h*(50*h) ≤ ∑ i ∈ group side z, (B i \ U).card := by
  obtain ⟨A,a,d,x,y⟩ := bisectRows sizes spread hp wide
  let side (i) := decide (i ∈ A)
  have f : group side false = Aᶜ := by ext; simp [group,side]
  have t : group side true = A := by ext; simp [group,side]
  refine ⟨side,?_⟩
  rintro (_|_)
  · rw [f]; exact ⟨d,y⟩
  rw [t]; exact ⟨a,x⟩

theorem Selection.hotBound (s : Selection ρ B k h P side J W)
    (hp : 0 < h) (space : n*k + h*k ≤ h*b) :
    k + (hot W h).card ≤ b := by
  have pay := sum_le_sum (s := hot W h) (fun x hx =>
    (show h ≤ freq W x from (mem_filter.mp hx).2.le))
  rw [sum_const,smul_eq_mul,← sumFrequency] at pay
  have lim (i) (_ : i ∈ (univ : Finset (Fin n))) : (hot W h ∩ W i).card ≤ k := by
    apply (card_le_card inter_subset_right).trans
    rw [s.size]
    have := s.high (!side i)
    omega
  have bound := pay.trans (sum_le_sum lim)
  rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_comm _ h] at bound
  apply le_of_mul_le_mul_left _ hp
  rw [mul_add]
  omega

theorem Selection.bookedCap (s : Selection ρ B k h P side J W)
    (i) : (booked B W h i).card ≤ n - ρ (J (!side i)) + (hot W h).card := by
  exact (card_union_le _ _).trans (Nat.add_le_add (s.size i).le (card_le_card inter_subset_right))

theorem Selection.abundant {d : ℕ} (s : Selection ρ B k h P side J W)
    (cap : k + (hot W h).card ≤ b)
    (room : c*n + n*b + 2*(P*n)*k ≤ d*(50*d))
    (z : Bool) (U : Finset E)
    (cheap : d*(50*d) ≤ ∑ i ∈ group side z, (B i \ U).card) :
    c*n ≤ ∑ i, (available B W h side J z i \ U).card := by
  have step (i) (hi : i ∈ group side z) :
      (B i \ U).card ≤ b + (lost B W h side J i).card +
        (available B W h side J z i \ U).card := by
    have eq := mem_group.mp hi
    have sub : B i \ U ⊆ (booked B W h i ∪ lost B W h side J i) ∪
        (available B W h side J z i \ U) := by
      intro x hx
      simp only [available,lost,eq,ite_true,mem_union,mem_sdiff,mem_inter] at *
      tauto
    have le : (booked B W h i).card ≤ b := by
      have := s.high (!side i)
      have := s.bookedCap i
      omega
    exact (card_le_card sub).trans ((card_union_le _ _).trans
      (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add le le_rfl)) le_rfl))
  have sum := cheap.trans ((sum_le_sum step).trans (sum_le_sum_of_subset (subset_univ _)))
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at sum
  have charge := s.charge
  have diff : n+n ≤ rating ρ J + 2*k := by
    have := s.high true
    have := s.high false
    unfold rating
    omega
  have bound := Nat.mul_le_mul_left (P*n) diff
  rw [mul_add (P*n) (rating ρ J),← mul_assoc (P*n) 2,mul_comm (P*n) 2] at bound
  omega

theorem Selection.selectBlock [Nonempty E] (s : Selection ρ B k h P side J W)
    (law : RankLaw ρ) (full : ρ univ = n)
    (cap : k + (hot W h).card ≤ b) (wide : 9*b ≤ n)
    (nn : 0 < n) (z : Bool) (many : n ≤ 3*(group side (!z)).card) :
    ∃ O L, Block ρ (J z) (group side (!z)) (booked B W h) O L b := by
  let r := n - ρ (J z) + (hot W h).card
  have bound := s.high z
  have rb : r ≤ b := by unfold r;omega
  have pad (i) (hi : i ∈ group side (!z)) :
      ∃ Z : Finset E, booked B W h i ⊆ Z ∧ Z ⊆ J z ∪ booked B W h i ∧ Z.card = r ∧
        ρ (J z ∪ Z) = n := by
    have eq : (!side i) = z := by simp [mem_group.mp hi]
    have sz := s.bookedCap i
    rw [eq] at sz
    have floor := law.bound (J z)
    have sub : J z ⊆ J z ∪ booked B W h i := subset_union_left
    have rle : r ≤ (J z ∪ booked B W h i).card := by have := card_le_card sub; omega
    obtain ⟨Z,hz,sub',eq'⟩ := exists_subsuperset_card_eq subset_union_right sz rle
    refine ⟨Z,hz,sub',eq',?_⟩
    have ind := s.ind i
    rw [s.size,eq] at ind
    unfold over at ind
    have le := law.mono (union_subset_union (Subset.refl (J z))
      ((show W i ⊆ booked B W h i from subset_union_left).trans hz))
    have up := (law.mono (subset_univ (J z ∪ Z))).trans_eq full
    have lo := (law.mono (subset_univ (J z))).trans_eq full
    have lo2 := law.mono (show J z ⊆ J z ∪ W i from subset_union_left)
    omega
  obtain ⟨O,L,hO⟩ := blockOfPadded law full (by omega : 0 < (group side (!z)).card)
    (r := r) (F := J z) (a := (hot W h).card) rfl (by omega) pad
  exact ⟨O,L,{hO with width := fun j => (hO.width j).trans rb}⟩

end RotaHighGirth.Growing.ESpread
