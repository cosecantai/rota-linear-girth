module
public import RotaHighGirth.ESpreadWrapper

/-! Install prescriptions, remove heavy repetitions and then remove light
repetitions using admissible choices without changing prescribed entries. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid Request
open scoped Classical
variable {E : Type*} [DecidableEq E] {n b H h a : ℕ} {B : Fin n → Finset E}
    {O G G₀ : Grid n E} {L : Fin n → Finset (Fin n)}

def LightImprovement (B : Fin n → Finset E) (O : Grid n E) (L : Fin n → Finset (Fin n))
    (a h : ℕ) : Prop :=
  ∀ {G : Grid n E} {X i : Fin n} {c : Choices n}, (∀ i, (B i).card = n) →
    i ∉ L X → (∃ r, r ≠ i ∧ G X i = G X r) →
    Installed B G O L h → HeavyProper B G h → Suitable B G L a h {X} ∅ X X i c →
    ∃ U, Installed B U O L h ∧ HeavyProper B U h ∧ cells G U ≤ 12+6*a ∧
      value (fun _ => True) G < value (fun _ => True) U

private theorem installBounds (big : 2560000 ≤ H) (large : H^200 ≤ n)
    (small : b*H^300 ≤ n) :
    0 < n/H ∧ 64*b ≤ n/H ∧ n*b ≤ (n/H)*(n/H) ∧ 22*b < n/H^20 ∧
    n*(21*b)*(12+6*H^50+1) ≤ n*(b*H^70) ∧ H^100*(n*(b*H^70)) ≤ n*n := by
  have hp : 0 < H := by omega
  have hn := (Nat.le_self_pow (by decide : 200 ≠ 0) H).trans large
  have pos := Nat.div_pos hn hp
  have haux (p) (le : p ≤ 300) : b*H^p ≤ n :=
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp le)).trans small
  have bh : H^2*b ≤ n/H := by
    apply (Nat.le_div_iff_mul_le hp).mpr
    rw [mul_comm (H^2),mul_assoc,← pow_succ]
    exact haux 3 (by decide)
  have sparse := (Nat.mul_le_mul_right b ((by omega : 64 ≤ H).trans
    (Nat.le_self_pow (by decide : 2 ≠ 0) H))).trans bh
  refine ⟨pos,sparse,?_,?_,?_,?_⟩
  · have nh : n ≤ H^2*(n/H) := by
      refine (Nat.lt_mul_div_succ n hp).le.trans ?_
      rw [sq,mul_assoc]
      exact Nat.mul_le_mul_left _ (le_trans (by omega) (Nat.mul_le_mul_right _ (by omega : 2 ≤ H)))
    refine (Nat.mul_le_mul_right b nh).trans ?_
    rw [mul_right_comm]
    exact Nat.mul_le_mul_right _ bh
  · have a : 23*b ≤ n/H^20 := by
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [mul_comm 23,mul_assoc]
      refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega : 23 ≤ H))).trans ?_
      rw [← pow_succ']
      exact haux 21 (by decide)
    have := Nat.div_pos ((Nat.pow_le_pow_right hp (by decide : 20 ≤ 200)).trans large)
      (by positivity)
    omega
  · rw [mul_assoc n,mul_comm 21,mul_assoc b]
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    have one : 0 < H^50 := by positivity
    have hi := Nat.mul_le_mul_right (H^50) (by omega : 500 ≤ H)
    rw [← pow_succ'] at hi
    exact le_trans (by omega) (hi.trans (Nat.pow_le_pow_right hp (by decide : 51 ≤ 70)))
  · rw [mul_left_comm,mul_left_comm (H^100),← pow_add]
    exact Nat.mul_le_mul_left _ (haux 170 (by decide))

theorem installation (big : 2560000 ≤ H) (large : H^200 ≤ n)
    (exp : 16*n^3 < 2^(n/H/2)) (bases : ∀ i, (B i).card = n)
    (spread : SpreadRows B (100*(n/H))) (small : b*H^300 ≤ n)
    (pres : Prescriptions B O L b (n/H)) (init : Initial B G₀ (n/H) (n/H^20) (n/H) (n/H^20))
    (density : ∀ {V}, Initial B V (n/H) (n/H^20) (n/H) (n/H^20) → DenseChoices B O L V H)
    (improve : LightImprovement B O L (H^50) (n/H)) :
    ∃ V G, Initial B V (n/H) (n/H^20) (n/H) (n/H^20) ∧
      Proper B G ∧ Keeps L O G ∧ cells V G ≤ n*(b*H^70) := by
  obtain ⟨pos,sparse,load,room,limit,budget⟩ := installBounds big large small
  have hp : 0 < H := by omega
  have high := Nat.le_self_pow (by decide : 200 ≠ 0) H
  have hn : 0 < n := by omega
  obtain ⟨V,ini,overlap⟩ := permutedGrid bases init pres.width hn sparse exp
  obtain ⟨W,pg,near⟩ := installRows bases spread pres ini.proper pos hn (by omega) load overlap
  obtain ⟨R,pr,hpR,dist⟩ := repairHeavy ini bases spread pos pres (by omega) pg near room
  let pred := fun U => Installed B U O L (n/H) ∧ HeavyProper B U (n/H)
  have start : pred R := ⟨pr,hpR⟩
  suffices ∃ U, pred U ∧ Proper B U ∧ cells V U ≤ n*(21*b)*(12+6*H^50+1) by
    obtain ⟨U,pu,good,close⟩ := this
    exact ⟨V,U,ini,good,pu.1.keeps,close.trans limit⟩
  refine iterateRepair (fun _ => True) pred (Proper B) ini.proper bases
    (fun _ p => p.1.rows) start _ _ dist ?_
  intro T pt cost fail
  have bad : ¬∀ j, Function.Injective (T j) := fun m => fail ⟨m,pt.1.rows⟩
  unfold Function.Injective at bad
  push Not at bad
  obtain ⟨X,i,r,eq,ne⟩ := bad
  obtain ⟨t,free,id⟩ := duplicateFree pt.1.keeps pres eq ne
  have dup : ∃ s, s ≠ t ∧ T X t = T X s := by
    by_cases m : i = t
    · exact ⟨r,m ▸ ne.symm,id.trans eq⟩
    exact ⟨i,m,id⟩
  have lt : light B (n/H) (T X t) := by
    by_contra hot
    obtain ⟨s,st,e⟩ := dup
    exact st (pt.2 X t s hot e).symm
  have nearT := (Nat.mul_le_mul_left _ (cost.trans limit)).trans budget
  have choices := density ini (Z:={X}) (W:=∅) (X:=X) (Y:=X) pt.1 nearT
    (by simpa using (Nat.pow_le_pow_right hp (by decide : 90 ≤ 200)).trans large)
    (by simp) free (fun p => False.elim (p lt)) (by simp) (by simp)
  obtain ⟨c,ok⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (lt_of_lt_of_le
    (show 0 < n^7 by positivity) choices))
  obtain ⟨U,u,hu,price,gain⟩ := improve bases free dup pt.1 pt.2 (mem_filter.mp ok).2
  exact ⟨U,⟨u,hu⟩,price,gain⟩

end RotaHighGirth.Growing.ESpread
