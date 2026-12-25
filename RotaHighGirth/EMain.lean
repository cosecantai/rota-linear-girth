module
public import RotaHighGirth.EPrescription
public import RotaHighGirth.ESpreadBounds
public import RotaHighGirth.ESpreadShort
public import RotaHighGirth.ESpreadScale
public import RotaHighGirth.EBudgets
public import RotaHighGirth.ERepair

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid RotaAllocation RotaSmallExcess
open scoped Classical
universe u

structure Interfaces (H : ℕ) : Prop where
  install : ∀ {E : Type u} [DecidableEq E] [Fintype E] {n b : ℕ}
    {B : Fin n → Finset E} {O G₀ : Grid n E} {L : Fin n → Finset (Fin n)},
    2560000 ≤ H → H^200 ≤ n → 16*n^3 < 2^(n/H/2) →
    (∀ i, (B i).card = n) → Request.SpreadRows B (100*(n/H)) →
    b*H^300 ≤ n → Prescriptions B O L b (n/H) →
    Initial B G₀ (n/H) (n/H^20) (n/H) (n/H^20) →
    ∃ V G, Initial B V (n/H) (n/H^20) (n/H) (n/H^20) ∧
      Proper B G ∧ Keeps L O G ∧ cells V G ≤ n*(b*H^70)
  helper : ∀ {E : Type u} [DecidableEq E] [Fintype E] {n b k A C : ℕ}
    {M : Matroid E} {B : Fin n → Finset E} {O V : Grid n E} {L : Fin n → Finset (Fin n)},
    2560000 ≤ H → H^200 ≤ n → 16*n^3 < 2^(n/H/2) →
    M.eRank = n → (∀ i, M.IsBase (B i)) → Girth M n k →
    Request.SpreadRows B (100*(n/H)) → b*H^300 ≤ n → Prescriptions B O L b (n/H) →
    Initial B V (n/H) (n/H^20) (n/H) (n/H^20) →
    k ≤ A → H^100*A ≤ n → H^100*C ≤ n^2 → GroupMoves M B O L V (H^120) (H^100) A C

variable {E : Type u} [DecidableEq E] {M : Matroid E} {H n k : ℕ} {B : Fin n → Finset E}

set_option maxHeartbeats 1600000 in
theorem finiteSpread [Fintype E] (hooks : Interfaces.{u} H)
    (large : 10^200 ≤ H) (nn : H^1000 ≤ n) (types : (H^10)^(H^15) ≤ n)
    (kp : 0 < k) (kn : H^1000*k ≤ n)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (spread : Request.SpreadRows B (100*(n/10^28))) : Full M B := by
  have hp : 0 < H := by omega
  have big : 2560000 ≤ H := by omega
  have high := Nat.le_self_pow (by decide : 1000 ≠ 0) H
  have nl := high.trans nn
  have h100 := (Nat.pow_le_pow_right hp (by decide : 100 ≤ 1000)).trans nn
  have h200 := (Nat.pow_le_pow_right hp (by decide : 200 ≤ 1000)).trans nn
  have kn100 := (Nat.mul_le_mul_right k (Nat.pow_le_pow_right hp (by decide : 100 ≤ 1000))).trans kn
  have two := (Nat.mul_le_mul_right k ((by omega : 2 ≤ H).trans high)).trans kn
  obtain ⟨space,bw,room,plenty,hc,cd⟩ := exteriorBounds nn large kn kp
  obtain ⟨small,ab,cb,cost,margin,allow,plen⟩ := budgets big kn
  have sp {q} (le : q ≤ 100*(n/10^28)) : Request.SpreadRows B q :=
    fun S sz => (Nat.mul_le_mul_right n le).trans (spread S sz)
  have size (i) := baseSize rk (rows i)
  obtain ⟨O,L,pres,ext⟩ := prescribe rk rows spread (by omega) (by omega)
    (Nat.div_pos nl hp) space bw room
  obtain ⟨G₀,ini⟩ := initial size (sp (by omega : 20*(n/H) ≤ 100*(n/10^28))) big h100 types
  have sp' := sp (hc.trans cd)
  have exp := exponential big nn
  obtain ⟨V,G,iniV,pg,keeps,dist⟩ := hooks.install big h200 exp size sp' small pres ini
  have ka : k ≤ H^120*k := Nat.le_mul_of_pos_left k (by positivity)
  have moves := hooks.helper big h200 exp rk rows hg sp' small pres iniV ka ab cb
  have lock (j) : H^100*(L j).card ≤ n := by
    refine (Nat.mul_le_mul_left _ (pres.width j)).trans ?_
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (by decide : 100 ≤ 300))).trans small
  have short := shortRepairs (O:=O) rk rows hg (sp cd) iniV big h100
    (by decide : 1 ≤ (10:ℕ)^70) (by omega) le_rfl kn100 lock (le_refl (H^100)) ab cb
  exact repairAll ⟨rk,rows,hg,kp,two,by positivity,by positivity,ext,moves,short,plenty⟩
    pg keeps ((Nat.add_le_add_right dist _).trans cost) margin allow plen


private theorem finiteGirth [Fintype E] (kn : k ≤ n)
    (ind : ∀ X : Finset E, X.card + k ≤ n → M.Indep X) : Girth M n k := by
  intro C circ
  have fin := Set.toFinite C
  rw [← fin.coe_toFinset, Set.encard_coe_eq_coe_finsetCard]
  apply ENat.natCast_le_natCast.mpr
  by_contra! bad
  have yes := ind fin.toFinset (by omega)
  rw [fin.coe_toFinset] at yes
  exact circ.not_indep yes

set_option maxHeartbeats 1200000 in
/-- The linear girth grid theorem follows from installation and helper moves. -/
theorem linearGirthGrid (hooks : Interfaces.{u} H) (large : 10^200 ≤ H) :
    ∃ d N₀ : ℕ, 0 < d ∧ ∀ n : ℕ, N₀ ≤ n → ∀ k : ℕ, d*k ≤ n →
    ∀ {E : Type u} [DecidableEq E] (M : Matroid E) (B : Fin n → Finset E),
    M.eRank = n → (∀ i, M.IsBase (B i)) →
    (∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard) →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  have hp : 0 < H := by omega
  refine ⟨H^1000,max (2*N) (max (H^1000) ((H^10)^(H^15))),by positivity,?_⟩
  intro n bound k kk E inst M B rk rows hg
  obtain ⟨high,nn,types⟩ := (show 2*N ≤ n ∧ H^1000 ≤ n ∧ (H^10)^(H^15) ≤ n by
    simpa only [max_le_iff] using bound)
  have hs := Nat.le_self_pow (by decide : 1000 ≠ 0) H
  have hn := hs.trans nn
  obtain ⟨P,A,_,nr,nb,girth,_,_,lift⟩ := representativeCost (by omega) rk rows hg ∅
  obtain ⟨Q,D,_,qr,db,ind,_,_,back⟩ := finiteLabels (by omega) nr nb girth ∅
  have ten := (Nat.mul_le_mul_right k ((by omega : 10^10 ≤ H).trans hs)).trans kk
  have full : Full Q D := by
    by_cases spread : Request.SpreadRows D (100*(n/10^28))
    · have kn : H^1000 * max 1 k ≤ n := by
        rcases le_total 1 k with h|h
        · rw [max_eq_right h]; exact kk
        · rw [max_eq_left h,mul_one]; exact nn
      apply finiteSpread hooks large nn types (by omega : 0 < max 1 k) kn qr db _ spread
      apply finiteGirth (by omega)
      exact fun X h => ind X (by omega)
    unfold Request.SpreadRows at spread
    push Not at spread
    obtain ⟨U,sz,cost⟩ := spread
    have lo := Nat.mul_le_mul_right n (Nat.div_mul_le_self n (10^28))
    exact finiteConcentrated ext high (by omega) qr db ind ten sz (by
      refine (Nat.mul_le_mul_left _ cost.le).trans ?_
      rw [sq]
      apply le_trans _ lo
      calc
        _ = (10^25*100)*(n/10^28)*n := by ring
        _ ≤ 10^28*(n/10^28)*n := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))
        _ = _ := by rw [mul_comm (10^28)])
  obtain ⟨G,pg,base⟩ := lift (back full)
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing.ESpread
