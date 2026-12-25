module
public import RotaHighGirth.ERepairScale

/-! Two-level induction for Part E §8. The restart only uses an earlier
outer level. A common unchanged donor uses the preceding inner level. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

open Budget

theorem repairLevel (ctx : Setting M B O L G₀ k c P D b A C)
    (margin : 10^12*b*D*k ≤ n) (allow : 10^9*b*k ≤ A) (supply : 10^6*(D+b) ≤ P)
    (p : ℕ) (validP : valid (2*k) p) (h : ℕ) (pos : 0 < h) (high : h ≤ 2*k)
    (lo : 2*k ≤ 65536^p*h) (hi : h ≤ ceiling (2*k) p) :
    Rule M B O L G₀ k C h (9*b*T p) (b*T p) (8*h) (width b (2*k) h) := by
  induction p using Nat.strong_induction_on generalizing h with
  | ind p outer =>
    have kp := ctx.pos
    have np := ctx.room
    have bp := ctx.cost
    obtain ⟨v,vpos,vhi,vt,small⟩ := restartSize validP (by omega)
    have inner (j : ℕ) (sub : j ≤ p) (g f : ℕ) (gp : 0 < g) (gh : g ≤ 2*k)
        (gl : 2*k ≤ 65536^j*g) (few : f ≤ 8*g)
        (fcap : f ≤ 8*(ceiling (2*k) p + (p-j))) :
        Rule M B O L G₀ k C g (10*b*T p - b*units p j) (b*units p j)
          f (width b (2*k) g) := by
      induction j using Nat.strong_induction_on generalizing g f with
      | ind j ih =>
        have max := localBound validP allow
        obtain ⟨spare,var⟩ := wideBudget allow kp bp gh few
        let a := 10*b*T p - b*units p j
        have near : a ≤ 10*b*T p := Nat.sub_le ..
        have pay := restartPay (b:=b) p j
        have start : Route M B O L G₀ k b A C v 0 (b*Q p) f 0 (v = 2*k) := by
          rcases small with eq|⟨q,lt,ok,e,l,u,extra⟩
          · have q : 0 < Q p := by unfold Q; positivity
            exact Or.inl ⟨eq,(Nat.mul_one b).symm.trans_le (Nat.mul_le_mul_left b q),spare,eq⟩
          apply Or.inr
          rw [← e]
          apply (outer q lt ok v vpos vhi l u).relax
          · have tq : 0 < T q := by unfold T; positivity
            have le := Nat.mul_le_mul_left b tq
            linarith
          · exact le_rfl
          · omega
          · unfold width
            split <;> linarith [Nat.zero_le (b*v)]
        by_cases eq : g = 2*k
        · have q : 0 < Q p := by unfold Q;positivity
          exact ruleStep ctx gp gh pay vpos vhi pay (by omega) var (near.trans max)
            (chargeSupply margin supply ctx.ratio kp gp (by omega) vt vpos near few (by omega))
            (Or.inl ⟨eq,(Nat.mul_one b).symm.trans_le (Nat.mul_le_mul_left b q),spare,eq⟩) start
        have lt : g < 2*k := lt_of_le_of_ne gh eq
        have jpos : 0 < j := by
          by_contra! zero
          rw [show j = 0 by omega,pow_zero,one_mul] at gl
          omega
        let m := min (65536*g) (2*k)
        have mp : 0 < m := by unfold m;omega
        have mh : m ≤ 2*k := min_le_right ..
        have grow : g+1 ≤ m := by unfold m;omega
        have bound : 2*k ≤ 65536^(j-1)*m := by
          unfold m
          rw [mul_min_of_nonneg _ _ (Nat.zero_le _)]
          apply le_min
          · rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel jpos]
            exact gl
          · have big : 0 < (65536:ℕ)^(j-1) := by positivity
            exact (one_mul _).symm.trans_le (Nat.mul_le_mul_right _ big)
        have payment : b+9*(b*units p (j-1)) ≤ b*units p j := by
          have h := innerPay (p:=p) (j:=j-1) (b:=b)
          rwa [Nat.sub_add_cancel jpos] at h
        have next : Route M B O L G₀ k b A C m a (b*units p (j-1)) f
            (width b (2*k) g) (g = 2*k) := by
          apply Or.inr
          have call := ih (j-1) (by omega) (by omega) m (f+8) mp mh bound (by omega) (by omega)
          apply call.relax _ le_rfl le_rfl (stretch lt b)
          have lim := Nat.mul_le_mul_left b (unitsSmall sub)
          have le : b*T p ≤ 10*b*T p := by linarith [Nat.zero_le (b*T p)]
          unfold a
          omega
        exact ruleStep ctx mp mh payment vpos vhi pay (by omega) var (near.trans max)
          (chargeSupply margin supply ctx.ratio kp gp (by omega) vt vpos near few (min_le_left ..))
          next start
    have fin := inner p le_rfl h (8*h) pos high lo le_rfl (by omega)
    have le := Nat.mul_le_mul_left b (unitsSmall (p:=p) (j:=p) le_rfl)
    apply fin.relax _ le le_rfl le_rfl
    linarith [Nat.sub_add_cancel
      (show b*units p p ≤ 10*b*T p by linarith [Nat.zero_le (b*T p)])]

end RotaHighGirth.Growing.ESpread
