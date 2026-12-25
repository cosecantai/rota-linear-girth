module
public import RotaHighGirth.GrowingHeavyBalance
public import RotaHighGirth.GrowingBoost
public import RotaHighGirth.GrowingRound

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k h r : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v : Fin n}
variable {L : Fin n → Finset (Fin n)} {F : Active M n} {H : Finset E} {S : Finset (Fin n)}

theorem Best.near (opt : Best M B L O G r) (lo : 1 ≤ r) (hi : r ≤ 10)
    (pg : Proper B O) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (hk : 1 ≤ k) (nn : 3 ≤ n) : distance O G ≤ 50*k*n := by
  have bound (j : Fin n) : charge M (cols O j) ≤ 2*k := by
    obtain ⟨A,_,sub,sz⟩ := exists_subsuperset_card_eq (empty_subset _) (Nat.zero_le _)
      (show n-k ≤ (cols O j).card by rw [pg.size]; omega)
    have ind := smallIndep hg ((coe_subset.mpr sub).trans (pg.ground rows j)) sz.le
    have le : rank M A ≤ rank M (cols O j) := by
      apply ENat.natCast_le_natCast.mp
      rw [rankCast,rankCast]
      exact M.eRk_mono (coe_subset.mpr sub)
    rw [rank_indep.mpr ind,sz] at le
    rw [charge,pg.size]
    omega
  have sum : total M O ≤ 2*k*n := by
    have agg := sum_le_sum (s := univ) (fun j _ => bound j)
    rw [sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,mul_comm] at agg
    exact agg
  have z := opt.minimal O pg (fun _ _ _ => rfl)
  rw [ite_eq_right (by omega : r ≠ 0),show distance O O = 0 by simp [distance]] at z
  have : 3 ≤ k*n := by nlinarith
  rw [mul_assoc] at sum ⊢
  omega

theorem outsideIndex (F : Active M n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (many : 3*k ≤ F.I.card) (nonempty : F.I.Nonempty)
    (spread : Request.SpreadRows B (1000*h)) :
    ∃ i ∈ F.I, 650*h*n ≤ ∑ j, away (B j) (M.closure (F.B.erase (F.b i))) := by
  have cnt := sum_le_sum (s := univ) (fun j _ =>
    rowOutside F rk hg many (rows j).subset_ground)
  rw [← mul_sum,← mul_sum,sum_comm] at cnt
  apply exists_le_of_sum_le nonempty
  rw [sum_const,Nat.nsmul_eq_mul]
  have le := Nat.mul_le_mul_left F.I.card (spread F.B (baseSize rk F.base).le)
  nlinarith only [le,cnt,Nat.zero_le (F.I.card * h * n)]

/-- Count directly in the new grid. The atypical columns cannot absorb
all the occurrences outside the new bad closure. -/
theorem typicalPartner (pg : Proper B G) (sizes : ∀ i, (B i).card = n)
    (few : 100*(univ.filter fun j => 10*h < (H \ cols G j).card).card < 1000*h)
    (Y : Set E) (low : 650*h*n ≤ ∑ i, away (B i) Y) (nn : 0 < n) :
    ∃ j, (H \ cols G j).card ≤ 10*h ∧ 600*h ≤ away (cols G j) Y := by
  let P (j : Fin n) := 10*h < (H \ cols G j).card
  by_contra! no
  have upper (j : Fin n) : away (cols G j) Y ≤ 600*h + if P j then n else 0 := by
    split
    · have small : away (cols G j) Y ≤ n := (card_le_card (filter_subset _ _)).trans_eq (pg.size j)
      omega
    · exact (no j (le_of_not_gt (by assumption))).le.trans (Nat.le_add_right ..)
  have sum := sum_le_sum (s := univ) (fun j _ => upper j)
  rw [awaySum pg sizes,sum_add_distrib,← sum_filter,sum_const,sum_const,
    card_univ,Fintype.card_fin,Nat.nsmul_eq_mul,Nat.nsmul_eq_mul] at sum
  have lt : (univ.filter P).card < 10*h := by unfold P; omega
  have := Nat.mul_lt_mul_of_pos_right lt nn
  nlinarith only [this,sum,low,Nat.zero_le (h*n)]

end RotaHighGirth.Growing
