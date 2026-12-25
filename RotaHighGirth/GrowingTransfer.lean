module
public import RotaHighGirth.GrowingTypical

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k h r : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v : Fin n}
variable {L : Fin n → Finset (Fin n)} {F : Active M n} {H : Finset E} {S : Finset (Fin n)}

/-- A balanced reference grid, with few fixed cells per column and
many departures from each potential basis. -/
structure Balanced (B : Fin n → Finset E) (O : Fin n → Fin n → E)
    (L : Fin n → Finset (Fin n)) (H : Finset E) (S : Finset (Fin n)) (k h : ℕ) : Prop where
  pg : Proper B O
  lock : ∀ j, (L j).card ≤ k
  good : ∀ j ∉ S, (H \ cols O j).card ≤ 4*h
  few : S.card ≤ h
  pos : 1 ≤ k
  big : 1000*(k+1) ≤ h
  scale : 100*k*n ≤ h*h
  narrow : 1000*h ≤ n
  spread : Request.SpreadRows B (1000*h)

theorem Fitted.transfer (fit : Fitted F B G L O u v r)
    (ref : Balanced B O L H S k h)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (lo : 1 ≤ r) (hi : r ≤ 9) (many : 3*k ≤ F.I.card) :
    ∃ G' w, ∃ F' : Active M n, Fitted F' B G' L O v w (nextLevel r) ∧
      500*h ≤ F'.I.card ∧ (H \ F'.B).card ≤ 10*h ∧
      (H \ F'.A).card ≤ (H \ F.B).card + 1 := by
  have hk := ref.pos
  have big := ref.big
  have nn := ref.narrow
  obtain ⟨i,hiI,low⟩ := outsideIndex F rk rows hg many (card_pos.mp (by omega)) ref.spread
  let G' := move G u v (F.P i)
  obtain ⟨opt,_,second⟩ := fit.step rk hiI (by omega)
  have bad : M.Dep (cols G' v) := by rw [show cols G' v = F.moved i from second]; exact F.movedDep hiI
  have cl : M.closure (cols G' v) = M.closure (F.B.erase (F.b i)) :=
    (congrArg (fun A : Finset E => M.closure (A : Set E)) second).trans (F.movedClosure hiI)
  have live : 1 ≤ nextLevel r := by cases r <;> simp only [nextLevel] <;> omega
  have step : nextLevel r ≤ 10 := (nextLevel_le r).trans (by omega)
  have close := opt.near live step ref.pg rows hg hk (by omega)
  have scale : 100000000*k*n ≤ (1000*h)^2 := by
    calc
      _ = 1000000 * (100*k*n) := by ring
      _ ≤ 1000000 * (h*h) := Nat.mul_le_mul_left _ ref.scale
      _ = _ := by ring
  have few := atypicalFew ref.pg opt.proper ref.good close ref.few (by omega) le_rfl (by omega) scale
  rw [← cl] at low
  obtain ⟨w,typ,freq⟩ := typicalPartner opt.proper (fun j => baseSize rk (rows j))
    few _ low (by omega)
  unfold G' at freq
  obtain ⟨F',fit',bound⟩ := opt.fan rk rows hg ref.lock bad w (by omega) step
  refine ⟨G',w,F',fit',by omega,by rw [fit'.second]; exact typ,?_⟩
  rw [fit'.first,second,Active.moved]
  refine le_trans (card_le_card ?_) (card_insert_le (F.b i) (H \ F.B))
  intro x hx
  simp only [mem_sdiff,mem_insert,mem_erase] at hx ⊢
  tauto

theorem Balanced.amplify (ref : Balanced B O L H S k h)
    (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (fit : Fitted F B G L O u v 1) (many : 3*k ≤ F.I.card) :
    ∃ G' u' v', ∃ F' : Active M n, Fitted F' B G' L O u' v' 3 ∧
      500*h ≤ F'.I.card ∧ (H \ F'.A).card ≤ 10*h+1 ∧ (H \ F'.B).card ≤ 10*h ∧
      distance O G' ≤ 50*k*n := by
  have := ref.big
  have := ref.narrow
  obtain ⟨G₁,v₁,F₁,fit₁,c₁,t₁,_⟩ := fit.transfer ref rk rows hg le_rfl (by decide) many
  obtain ⟨G₂,v₂,F₂,fit₂,c₂,t₂,d⟩ := fit₁.transfer ref rk rows hg (by decide) (by decide) (by omega)
  exact ⟨G₂,v₁,v₂,F₂,fit₂,c₂,by omega,t₂,
    fit₂.opt.near (by decide) (by decide) ref.pg rows hg ref.pos (by omega)⟩

end RotaHighGirth.Growing
