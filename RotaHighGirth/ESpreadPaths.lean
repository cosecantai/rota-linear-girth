module
public import RotaHighGirth.ESpreadFail

/-! Short alternating paths incur at most n/t extra losses. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C t : ℕ}
  {B : Fin n → Finset E} {O G G₀ V : Grid n E}
  {L : Fin n → Finset (Fin n)} {u v w : Fin n} {Z S : Finset (Fin n)} {x y : E}

omit [DecidableEq E] in
theorem longCount {I : Finset E} {Q : E → Finset (Fin n)}
    (dis : (I : Set E).PairwiseDisjoint Q) (width : n ≤ k*t) (pos : 0 < t) :
    I.card ≤ (I.filter fun i => (Q i).card ≤ t).card + k := by
  let D := I.filter fun i => ¬(Q i).card ≤ t
  have sub : D ⊆ I := filter_subset _ _
  have few : D.card ≤ k := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc
      _ = ∑ _i ∈ D, t := by simp
      _ ≤ ∑ i ∈ D, (Q i).card := sum_le_sum fun i hi => (lt_of_not_ge (mem_filter.mp hi).2).le
      _ = (D.biUnion Q).card := (card_biUnion (show (D : Set E).PairwiseDisjoint Q from fun _ ha _ hb => dis (sub ha) (sub hb))).symm
      _ ≤ n := (card_le_univ _).trans_eq (Fintype.card_fin _)
      _ ≤ _ := width
  exact (card_filter_add_card_filter_not (s:=I) (fun i => (Q i).card ≤ t)).symm.le.trans
    (Nat.add_le_add_left few _)

omit [DecidableEq E] in
theorem widen (hg : Girth M n k) : Girth M n (2*k) := by
  intro X hx
  exact le_trans (ENat.natCast_le_natCast.mpr (by omega)) (hg X hx)

theorem shortTargets (pg : Proper B G) (rows : ∀ i, M.IsBase (B i)) (hg : Girth M n k)
    (lock : ∀ j, (L j).card ≤ k) (width : n ≤ k*t) (pos : 0 < t)
    (dep : M.Dep (cols G u)) (v : Fin n) :
    ∃ T : Targets M (G u) (G v) (2*k) (L u ∪ L v), ∀ c ∈ T.J, (T.Q c).card ≤ t := by
  obtain ⟨T⟩ := Growing.targets pg rows hg lock dep v
  let J := T.J.filter fun c => (T.Q c).card ≤ t
  have sub : J ⊆ T.J := filter_subset _ _
  refine ⟨⟨J,T.z,T.Q,T.inj.mono (coe_subset.mpr sub),fun c hc => T.path c (sub hc),
    fun c hc => T.connected c (sub hc), fun _ ha _ hb => T.disj (sub ha) (sub hb),
    fun c hc => T.free c (sub hc), fun c hc => T.out c (sub hc),fun c hc => T.ok c (sub hc),
    T.active.trans ?_⟩,fun _ hc => (mem_filter.mp hc).2⟩
  have : T.J.card ≤ J.card+k := longCount T.disj width pos
  omega

end RotaHighGirth.Growing.ESpread
