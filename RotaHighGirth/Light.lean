module

public import RotaHighGirth.Concentration
public import RotaHighGirth.SpreadSelection

/-! The two forms of Theorem 1.2, including their real exponents. -/
@[expose] public section
namespace RotaHighGirth
open Finset Matroid
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n : ℕ} {B : Fin n → Finset E}

/-- The integer form, discharged using the local light-pair construction. -/
theorem spread (hn : 3 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (sp : Spread B) : Full M B :=
  spreadOfLight hn rk rows hg sp (lightConstruction rk rows hg)

/-- Every counterexample at girth at least n-1 is concentrated on some
n labels of the row union. -/
theorem concentration (hn : 3 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (bad : ¬Full M B) :
    ∃ U ⊆ univ.biUnion B, U.card = n ∧
      (n : ℝ)^2 - 10^4 * (n : ℝ)^((9 : ℝ)/5) < ∑ e ∈ U, (freq B e : ℝ) :=
  (concentration_iff (by omega) (fun i => baseSize rk (rows i))).mp
    (fun sp => bad (spread hn rk rows hg sp))

/-- Theorem 1.2 in grid form with no project-local definitions in the
statement. Since the threshold applies to the minimum, the lower bound is
imposed on the average outside every n-element subset of the row union. -/
theorem spreadGrid (hn : 3 ≤ n) (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (girth : ∀ C : Set E, M.IsCircuit C → (n-1 : ℕ) ≤ C.encard)
    (far : ∀ U ⊆ univ.biUnion B, U.card = n →
      10^4 * (n : ℝ)^((4 : ℝ)/5) ≤ (∑ i, ((B i \ U).card : ℝ)) / n) :
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  have full : Full M B := by
    by_contra bad
    obtain ⟨U,sub,size,high⟩ := concentration hn rk rows girth bad
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have low := (le_div_iff₀ hn').mp (far U sub size)
    have eq := congrArg (Nat.cast : ℕ → ℝ)
      (outside_plus_load (fun i => baseSize rk (rows i)) U)
    unfold outside at eq
    push_cast at eq
    rw [show (9 : ℝ)/5 = 4/5+1 by norm_num,Real.rpow_add_one hn'.ne',sq] at high
    linarith only [eq,high,low]
  obtain ⟨G,pg,base⟩ := full
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he
end RotaHighGirth
