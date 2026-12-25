module
public import RotaHighGirth.LocalFar
public import RotaHighGirth.Concentration

/-! The sharp finite occurrence and distance bounds of Corollary 2.4. -/
@[expose] public section
namespace RotaHighGirth
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n : ℕ} {M : Matroid E}
variable {B : Fin n → Finset E} {G : Fin n → Fin n → E} {u : Fin n}

/-- For a grid locally optimal under up to ten path switches, choose three
bad flats at depths at most two. Repetition allows for fewer than three.
The number L can be any upper bound on the total multiplicity of up to n-3
used labels, in particular the maximum from the paper. The two bounds
are cleared of denominators for exact arithmetic. -/
theorem farCorollary (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : HighGirth M n) (hn : 3 ≤ n) (cheap : Local M B G 20)
    (dep : M.Dep (cols G u)) (L : ℕ) (bound : ∀ S ⊆ univ.biUnion B,
      S.card ≤ n-3 → (∑ e ∈ S, freq B e) ≤ L) :
    ∃ H K P : Set E, BadFlat M B G H ∧ BadFlat M B G K ∧ BadFlat M B G P ∧
      ((univ.biUnion B).filter fun e => e ∈ H ∩ K ∩ P).card ≤ n-3 ∧
      ∃ F : Set E, (F = H ∨ F = K ∨ F = P) ∧
        n*n ≤ L + 3 * (∑ i, away (B i) F) ∧
        ∃ W a b, Local M B W 16 ∧ TwoSteps M G W ∧ a ≠ b ∧ M.Dep (cols W a) ∧
          M.closure (cols W a) = F ∧ n*n ≤ L + 3*(n-1)*away (cols W b) F := by
  have fail : ¬Triple M B G := fun tr => noPencil tr rk rows hg (by omega) cheap dep
  unfold Triple at fail
  push Not at fail
  obtain ⟨H,K,P,h,k,p,no⟩ := fail
  let U := univ.biUnion B
  let T := U.filter fun e => e ∈ H ∩ K ∩ P
  have small : T.card ≤ n-3 := by
    by_contra! bad
    obtain ⟨X,sx,hx⟩ := exists_subset_card_eq (show n-2 ≤ T.card by omega)
    have ss : (X : Set E) ⊆ H ∩ K ∩ P := fun _ a => (mem_filter.mp (sx a)).2
    exact no X hx (smallIndep hg (by omega) (fun _ a => h.lower (ss a).1.1) hx.le) ss
  have le : (∑ e ∈ T, freq B e) ≤ L := bound _ (filter_subset _ _) small
  have eq := outside_plus_load (fun i => baseSize rk (rows i)) T
  have row (i : Fin n) : (B i \ T).card ≤ away (B i) H + away (B i) K + away (B i) P := by
    refine le_trans ?_ ((awayUnion (A := B i) (H ∩ K) P).trans
      (Nat.add_le_add_right (awayUnion H K) _))
    apply card_le_card
    intro e he
    obtain ⟨ei,et⟩ := mem_sdiff.mp he
    exact omits.mpr ⟨ei,fun h => et (mem_filter.mpr ⟨mem_biUnion.mpr
      ⟨i,mem_univ _,ei⟩,h⟩)⟩
  have sum := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_add_distrib,sum_add_distrib] at sum
  unfold outside at eq
  have big : ∃ F : Set E, (F = H ∨ F = K ∨ F = P) ∧ BadFlat M B G F ∧
      n*n ≤ L + 3 * (∑ i, away (B i) F) := by
    by_cases h1 : n*n ≤ L + 3 * (∑ i, away (B i) H)
    · exact ⟨H,.inl rfl,h,h1⟩
    by_cases h2 : n*n ≤ L + 3 * (∑ i, away (B i) K)
    · exact ⟨K,.inr (.inl rfl),k,h2⟩
    exact ⟨P,.inr (.inr rfl),p,by omega⟩
  obtain ⟨F,hF,flat,large⟩ := big
  obtain ⟨W,a,opt,_,reach,bad,rfl⟩ := flat
  let Z := M.closure (cols W a)
  let D := univ.erase a
  have size : D.card = n-1 := by simp [D]
  obtain ⟨b,hb,top⟩ := exists_max_image D (fun j => away (cols W j) Z)
    (card_pos.mp (by omega))
  refine ⟨H,K,P,h,k,p,small,Z,hF,large,W,a,b,opt,reach,(mem_erase.mp hb).1.symm,bad,rfl,?_⟩
  have zero : away (cols W a) Z = 0 := by
    apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr (fun _ he => (mem_filter.mp he).2
      (M.subset_closure _ bad.subset_ground (mem_filter.mp he).1))
  have lim := sum_le_sum top
  rw [sum_const,size,Nat.nsmul_eq_mul] at lim
  have all : ∑ i, away (B i) Z ≤ (n-1)*away (cols W b) Z := by
    rw [← awaySum opt.1 (fun i => baseSize rk (rows i)),
      ← sum_erase_add _ _ (mem_univ a),zero,add_zero]
    exact lim
  rw [mul_assoc 3]
  exact large.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 all) _)
end RotaHighGirth
