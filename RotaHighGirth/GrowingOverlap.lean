module

public import RotaHighGirth.GrowingExceptions
public import RotaHighGirth.GrowingHeavy
public import RotaHighGirth.GrowingBoost

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v w : Fin n}
variable {L : Fin n → Finset (Fin n)} {S : Finset (Fin n)} {x y : E}

/-- After boosting, the numerical requirements of the three-column count
depend only linearly on k, together with an absolute minimum rank. -/
theorem boostedMargins {t d m w : ℕ} (large : 10000*k ≤ n) (floor : 24000 ≤ n)
    (many : n ≤ 4*t) (plenty : t ≤ 12*m) (dist : m ≤ d) (loss : m ≤ w+2*k) :
    100*k ≤ t ∧ 100*k ≤ d ∧ 100*(k+1) ≤ w ∧ 10*n ≤ w*t ∧ 10*n ≤ w*d := by
  have ht := Nat.mul_le_mul_left w (show 500 ≤ t by omega)
  have hd := Nat.mul_le_mul_left w (show 500 ≤ d by omega)
  omega

theorem finishAmplified (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (hk : 1 ≤ k) (scale : 24*k*k ≤ n)
    (wide : 36*k ≤ n) (spread : ∀ U : Finset E, U.card ≤ n → n*n ≤ 2*(∑ i, (B i \ U).card))
    (win : ∀ {L : Fin n → Finset (Fin n)} {O G : Fin n → Fin n → E}
      {u v : Fin n} {F : Active M n}, Fitted F B G L O u v →
      (∀ j, (L j).card ≤ k) → n ≤ 4*F.I.card → False)
    (pg : Proper B O) (lock : ∀ j, (L j).card ≤ k)
    (escape : ∀ j, ∀ T : Set E, M.closure T = T →
      (∑ i, away (B i) T) * (4*k) < n*n → (↑((L j).image (O j)) : Set E) ⊆ T → M.E ⊆ T) :
    Full M B := by
  obtain ⟨G,opt⟩ := minimize M pg L
  refine ⟨G,opt.proper,?_⟩
  intro u
  apply baseOfSize rk (opt.proper.size u)
  by_contra fail
  have dep := (not_indep_iff (opt.proper.ground rows u)).mp fail
  obtain ⟨v,hv⟩ := farPartner (k := k) rk rows opt.proper dep (by
    intro T closed few sub
    apply escape u T closed few
    intro e he
    obtain ⟨i,hi,rfl⟩ := mem_image.mp he
    rw [← opt.keep u hi]
    exact sub (mem_image_of_mem _ (mem_univ _)))
  have big : 6*k ≤ away (cols G v) (M.closure (cols G u)) :=
    Nat.le_of_mul_le_mul_right (by nlinarith only [hv,scale]) hk
  obtain ⟨F,fit,fa⟩ := opt.fan rk rows hg lock dep v (by omega)
  obtain ⟨G',u',v',F',fit',many⟩ := fit.boost rk rows hg lock (by omega)
    (by omega) (fun U sz => spread U sz.le)
  exact win fit' lock many

/-- This step also isolates the only remaining use of the cap after placement. -/
theorem viaBoost (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (hk : 1 ≤ k) (scale : 24*k*k ≤ n) (large : 1000*k ≤ n)
    (small : 100*((univ.biUnion B).filter fun e => 9*n < 20*freq B e).card ≤ n) :
    ∀ (_ : ∀ {L : Fin n → Finset (Fin n)} {O G : Fin n → Fin n → E}
      {u v : Fin n} {F : Active M n}, Fitted F B G L O u v →
      (∀ j, (L j).card ≤ k) → n ≤ 4*F.I.card → False), Full M B := by
  intro win
  let H := (univ.biUnion B).filter fun e => 9*n < 20*freq B e
  have cap (e : E) (he : e ∉ H) : 20*freq B e ≤ 9*n := by
    by_contra! bad
    have pos : 0 < freq B e := by omega
    obtain ⟨i,hi⟩ := card_pos.mp pos
    exact he (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩,bad⟩)
  obtain ⟨F,_,rank,dense⟩ := denseCoreOfSpread rk rows hg (4*k) (n*n) (by
    intro T _ size
    calc
      _ ≤ (2*k) * (2 * (∑ i, (B i \ T).card)) :=
        Nat.mul_le_mul (by omega) (exceptionalSpread rk rows H small cap T size)
      _ = _ := by ring)
  obtain ⟨A,L,hA,hL,lim,inj,sp⟩ := reserve rk rows hk (by omega) rank
  have sizes (i : Fin n) := baseSize rk (rows i)
  obtain ⟨P,J,hP,hJ,limJ,injJ,held,sub⟩ :=
    lockHeavy hA sizes hL lim inj (by omega) H small (fun _ h => (mem_filter.mp h).2)
  have nb : 100*H.card ≤ n := small
  obtain ⟨O,pg,keep⟩ := repairUnlocked hP sizes hJ limJ injJ
    (fun j i hi => cap _ (fun he => hi (held j i he))) (by omega) (by omega)
  obtain ⟨K,lock,eq⟩ := reduceLocks hL injJ sub keep
  apply finishAmplified rk rows hg hk scale (by omega) (exceptionalSpread rk rows H small cap) win pg lock
  intro j T closed few incl
  rw [eq] at incl
  have cover := Set.union_subset incl (dense T closed few)
  exact (sp j).trans ((M.closure_subset_closure cover).trans closed.subset)

/-- Up to n/100 labels can exceed the cap, even reaching frequency n. -/
theorem overlap (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (hk : 1 ≤ k) (scale : 24*k*k ≤ n) (large : 10000*k ≤ n) (floor : 24000 ≤ n)
    (small : 100*((univ.biUnion B).filter fun e => 9*n < 20*freq B e).card ≤ n) :
    Full M B := by
  let H := (univ.biUnion B).filter fun e => 9*n < 20*freq B e
  have cap (e : E) (he : e ∉ H) : 20*freq B e ≤ 9*n := by
    by_contra! bad
    have pos : 0 < freq B e := by omega
    obtain ⟨i,hi⟩ := card_pos.mp pos
    exact he (mem_filter.mpr ⟨mem_biUnion.mpr ⟨i,mem_univ _,(mem_filter.mp hi).2⟩,bad⟩)
  apply viaBoost rk rows hg hk scale (by omega) small
  intro L O G' u' v' F' fit' lock many
  obtain ⟨w,hm,hd⟩ := fit'.jointHeavy rk rows H small cap many
  have non : (F'.missing (cols G' w)).Nonempty := card_pos.mp (by omega)
  obtain ⟨x,hx⟩ := non
  obtain ⟨hi,h1,h2⟩ := mem_filter.mp hx
  have path := fit'.path _ hi
  have wu : w ≠ u' := by rintro rfl; exact h1 (mem_sdiff.mp path.mem).1
  have wv : w ≠ v' := by rintro rfl; exact h2 (mem_sdiff.mp path.symm.mem).1
  obtain ⟨D,loss⟩ := fit'.branches rk rows hg lock wu wv
  obtain ⟨a,b,c,d,e⟩ := boostedMargins large floor many hm hd loss
  exact D.contradiction rk hg hk a b c d e

/-- A grid of bases, with the frequency test imposed only on the number
of labels above 45 percent. The array is indexed by column, then row. -/
theorem overlapGrid (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (girth : ∀ C : Set E, M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard)
    (hk : 1 ≤ k) (scale : 24*k*k ≤ n) (large : 10000*k ≤ n) (floor : 24000 ≤ n)
    (small : 100*((univ.biUnion B).filter fun e =>
      9*n < 20*(univ.filter fun i => e ∈ B i).card).card ≤ n) :
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨G,pg,base⟩ := overlap rk rows girth hk scale large floor small
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing
