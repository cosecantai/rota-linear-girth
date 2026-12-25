module
public import RotaHighGirth.GrowingLowSpread
public import RotaHighGirth.GrowingHighSpread

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k h r : ℕ}
variable {B : Fin n → Finset E} {G O : Fin n → Fin n → E} {u v : Fin n}
variable {L : Fin n → Finset (Fin n)} {F : Active M n} {H : Finset E} {S : Finset (Fin n)}

open RotaSmallExcess

/-- Split on the existence of any small reference set. The two integer
capacities overlap, so ties require no additional assumptions. -/
theorem dichotomy {b : ℕ} (ext : TriangleThreshold r) (large : 2*r ≤ n)
    (floor : 10^100 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (hk : 1 ≤ k)
    (pos : 1 ≤ b) (le : b ≤ n) (power : 4*n*n ≤ 2^(100*b))
    (scale : 10^12*(b:ℝ)*(k+1)*Real.log n ≤ n)
    (cover : 1000*h*n ≤ b*(b*(k+1))) (narrow : 1000*h ≤ n)
    (high : 10^24*k*n^3 ≤ h^4) (slow : k^5 ≤ n) : Full M B := by
  by_cases spread : Request.SpreadRows B (1000*h)
  · exact highSpread rk rows hg hk slow floor narrow high spread
  unfold Request.SpreadRows at spread
  push Not at spread
  obtain ⟨U,sz,low⟩ := spread
  exact lowSpread ext large (by omega) rk rows hg U sz pos le power scale
    (low.le.trans cover)

/-- Finite version on the original entries, after parallel simplification
only for the girth test. No assumption on the overlaps of the input bases. -/
theorem arbitraryGrid {b : ℕ} (ext : TriangleThreshold r) (large : 2*r ≤ n)
    (floor : 10^100 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (girth : ∀ C : Set E, C ⊆ ↑(univ.biUnion B) →
      Set.InjOn (fun e => M.closure {e}) C → M.IsCircuit C → (n-k+1 : ℕ) ≤ C.encard)
    (hk : 1 ≤ k) (pos : 1 ≤ b) (le : b ≤ n) (power : 4*n*n ≤ 2^(100*b))
    (scale : 10^12*(b:ℝ)*(k+1)*Real.log n ≤ n)
    (cover : 1000*h*n ≤ b*(b*(k+1))) (narrow : 1000*h ≤ n)
    (high : 10^24*k*n^3 ≤ h^4) (slow : k^5 ≤ n) :
    ∃ F : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => F j i) ∧ univ.image (fun j => F j i) = B i) ∧
      (∀ j, Function.Injective (F j) ∧ M.IsBase (univ.image (F j))) := by
  obtain ⟨P,A,_,nr,nb,hg,_,_,lift⟩ := representativeCost (by omega) rk rows girth ∅
  obtain ⟨F,pg,base⟩ := lift (dichotomy ext large floor nr nb hg hk pos le power
    scale cover narrow high slow)
  refine ⟨F,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => F j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing
