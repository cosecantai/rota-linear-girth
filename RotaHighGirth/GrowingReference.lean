module

public import RotaHighGirth.GrowingConcentrated
public import RotaHighGirth.GrowingExact

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

/-- A fixed reference set of n labels, mean distance at most a and
maximum distance at most d. There is no circuit size hypothesis. -/
theorem referenceGrid :
    ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ {E : Type*} [DecidableEq E]
    (M : Matroid E) (B : Fin n → Finset E) (U : Finset E) (d a : ℕ),
    M.eRank = n → (∀ i, M.IsBase (B i)) → U.card = n →
    1 ≤ d → (∀ i, (B i \ U).card ≤ d) → (∑ i, (B i \ U).card) ≤ n*a →
    4800*((d:ℝ)+100*a)*Real.log n ≤ n →
    ∃ G : Fin n → Fin n → E,
      (∀ i, Function.Injective (fun j => G j i) ∧ univ.image (fun j => G j i) = B i) ∧
      (∀ j, Function.Injective (G j) ∧ M.IsBase (univ.image (G j))) := by
  obtain ⟨N,ext⟩ := triangleInput
  refine ⟨max (2*N) 1000000,?_⟩
  intro n large E inst M B U d a rk rows size pos few total lim
  let m := 400*(d+100*a)
  have hm : 0 < m := by unfold m; omega
  have nn : 0 < n := by omega
  have scale : 12*Real.log n/n ≤ 1/(m:ℝ) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    unfold m
    push_cast
    linarith
  have pay : 400*(n*d + 100*(∑ i, (B i \ U).card)) ≤ n*m := by
    calc
      _ ≤ 400*(n*d + 100*(n*a)) := by omega
      _ = _ := by unfold m; ring
  obtain ⟨G,pg,base⟩ := concentrated ext (by omega) (by omega) hm scale rk rows U size few pay
  refine ⟨G,fun i => ⟨?_,pg.rows i⟩,fun j => ⟨pg.injective j,base j⟩⟩
  have eq : (univ.image (fun j => G j i)).card = (univ : Finset (Fin n)).card := by
    rw [pg.rows i,baseSize rk (rows i),card_univ,Fintype.card_fin]
  exact fun _ _ he => (card_image_iff.mp eq) (mem_univ _) (mem_univ _) he

end RotaHighGirth.Growing
