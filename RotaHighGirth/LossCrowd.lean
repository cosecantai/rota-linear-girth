module
public import RotaHighGirth.LossStrong

/-! The last two expansion rounds. Count eligible pairs first by
source and then by target. -/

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

def lost (F Y : Fin n → Finset E) (row : E → Fin n) (j : Fin n) :=
  ∑ x ∈ F j, (mates F row x \ destinations Y x).card

theorem sent (h : Arena M U k A C F row) (Y : Fin n → Finset E) (S T : Finset (Fin n)) :
    (∑ j ∈ S, ∑ x ∈ F j, (T.filter fun i => x ∈ Y i).card) ≤ ∑ i ∈ T, (Y i).card := by
  rw [← sum_biUnion (fun i _ j _ ne => h.sepFree i j ne)]
  rw [countEdges (S.biUnion F) T (fun x i => x ∈ Y i)]
  apply sum_le_sum
  intro i _
  exact card_le_card fun x hx => (mem_filter.mp hx).2

theorem crossCount (h : Arena M U k A C F row) (Y : Fin n → Finset E)
    (j : Fin n) (T : Finset (Fin n)) :
    T.card*n ≤ (∑ x ∈ F j, (T.filter fun i => x ∈ Y i).card) + lost F Y row j + T.card*(6*k) := by
  have le := sum_le_sum (s:=T) (fun i _ => h.cross j i)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul,
    countEdges T (F j) (fun i x => i ∈ mates F row x)] at le
  apply le.trans
  apply Nat.add_le_add_right
  unfold lost
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro x _
  apply le_trans _ (card_union_le ..)
  apply card_le_card
  intro i hi
  obtain ⟨t,g⟩ := mem_filter.mp hi
  by_cases a : x ∈ Y i
  · exact mem_union_left _ (mem_filter.mpr ⟨t,a⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨g,fun r => a (mem_filter.mp r).2⟩)

theorem denseTargets (h : Arena M U k A C F row) (q : Scale n k b L)
    (Y : Fin n → Finset E) (many : 100*b ≤ S.card)
    (few : ∀ j ∈ S, lost F Y row j ≤ 10*b*n) :
    (hot Y (4*k*n))ᶜ.card ≤ 20*b := by
  let T := (hot Y (4*k*n))ᶜ
  have cap : (∑ i ∈ T, (Y i).card) ≤ T.card * (4*k*n) := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun i hi => le_of_not_gt fun fail =>
      mem_compl.mp hi (mem_filter.mpr ⟨mem_univ _,fail⟩)
  have le := sum_le_sum (s:=S) (fun j _ => crossCount h Y j T)
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul] at le
  have ul := (sent h Y S T).trans cap
  have e := sum_le_sum few
  rw [sum_const,smul_eq_mul] at e
  have w : 100*k ≤ S.card := by have := q.cost; omega
  have v := q.width
  have pos := q.pos
  have ub : 100*(4*k*n*T.card) ≤ 4*S.card*n*T.card := by
    linarith [Nat.mul_le_mul_right (n*T.card) w]
  have ub' : 100*(S.card*(T.card*(6*k))) ≤ S.card*T.card*n := by
    have c : 600*k ≤ n := by omega
    linarith [Nat.mul_le_mul_left (S.card*T.card) c]
  change T.card ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < S.card*n from Nat.mul_pos (by omega) (by omega))
  linarith [Nat.zero_le (S.card*T.card*n)]

theorem noDense (h : Arena M U k A C F row) (q : Scale n k b L)
    (many : ∀ i, 98*n ≤ 100*(A i).card) (r : Arrivals M U A C F Y row b)
    (strong : Sᶜ.card ≤ 20*b)
    (few : ∀ j ∈ S, lost F Y row j ≤ 10*b*n) : False := by
  have bound (j : Fin n) : potential A F row j ≤
      (∑ x ∈ F j, (destinations Y x).card) + lost F Y row j := by
    unfold potential lost
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro x _
    have a := h.mateSize x
    have c := card_sdiff_add_card_inter (mates F row x) (destinations Y x)
    have z := card_le_card (show mates F row x ∩ destinations Y x ⊆ destinations Y x from inter_subset_right)
    omega
  have base (j : Fin n) : lost F Y row j ≤ n*n := by
    unfold lost
    calc
      _ ≤ ∑ _x ∈ F j, n := by
        apply sum_le_sum
        intro x _
        exact (card_le_univ _).trans_eq (Fintype.card_fin _)
      _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ (h.le _)
  have total : ∑ j, lost F Y row j ≤ n*(10*b*n) + (20*b)*(n*n) := by
    rw [← sum_add_sum_compl S]
    have s := sum_le_sum few
    have t := sum_le_sum (s:=Sᶜ) (fun i _ => base i)
    rw [sum_const,smul_eq_mul] at s t
    exact Nat.add_le_add (s.trans (Nat.mul_le_mul_right _ ((card_le_univ _).trans_eq (Fintype.card_fin n))))
      (t.trans (Nat.mul_le_mul_right _ strong))
  have upper := sum_le_sum (s:=univ) (fun j _ => r.upper h q j many)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at upper
  have lower := sum_le_sum (s:=univ) (fun j _ => bound j)
  rw [sum_add_distrib] at lower
  have le : (∑ j, ∑ x ∈ F j, (destinations Y x).card) ≤ ∑ i, (Y i).card :=
    sent h Y univ univ
  have bp := q.cost
  have kp := q.pos
  have np := q.width
  have z : 0 < b*n*n := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
  linarith

end RotaHighGirth.Growing.Loss
