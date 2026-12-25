module

public import RotaHighGirth.GrowingFrequent

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid RotaAllocation
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k N : ℕ}
variable {B R S C : Fin n → Finset E} {H X : Finset E}
variable {O : Fin n → Fin n → E} {L : Fin n → Finset (Fin n)}

variable {Y G T V : Finset E} {a : ℕ}

/-- A dense set need not itself tolerate all small deletions. Maximize
a linear combination of nullity and cardinality to isolate a subset
which loses at most 99 rank units per 100 deletions. -/
theorem resilientCore (rk : M.eRank = n) (hg : Girth M n k)
    (ground : (H : Set E) ⊆ M.E) (size : H.card = n+a) (room : 3*k ≤ 99*a) :
    ∃ G ⊆ H, ((n-k : ℕ) : ℕ∞) ≤ M.eRk G ∧
      ∀ Y : Finset E, Y.card ≤ 2*k →
        100 * rank M G ≤ 100 * rank M (G \ Y) + 99*(Y ∩ G).card := by
  let good := H.powerset.filter fun U => n-k ≤ U.card
  let score (U : Finset E) := 100*(n-rank M U) + 99*U.card
  have start : H ∈ good := mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,by omega⟩
  obtain ⟨G,hg',opt⟩ := exists_max_image good score ⟨H,start⟩
  obtain ⟨sub,lo⟩ := mem_filter.mp hg'
  have inc := mem_powerset.mp sub
  have onG := (coe_subset.mpr inc).trans ground
  have r := projectRankLower hg onG
  rw [min_eq_right lo] at r
  refine ⟨G,inc,r,?_⟩
  intro Y few
  have eq := card_sdiff_add_card_inter G Y
  rw [inter_comm G] at eq
  have bound : (Y ∩ G).card ≤ Y.card := card_le_card inter_subset_left
  have step : score (G \ Y) ≤ score G := by
    by_cases big : n-k ≤ (G \ Y).card
    · exact opt _ (mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans inc),big⟩)
    have ind := smallIndep hg ((coe_subset.mpr (sdiff_subset (s := G) (t := Y))).trans onG)
      (le_of_not_ge big)
    apply le_trans _ (opt H start)
    unfold score
    rw [rank_indep.mpr ind]
    omega
  unfold score at step
  have := rankBound rk G
  have := rankBound rk (G \ Y)
  omega

/-- Adjoining G to T costs only the rank lost in deleting Y from G if
all the survivors are already in T. -/
theorem rankRecover (inside : G \ Y ⊆ T) :
    rank M (G \ Y) + rank M (T ∪ G) ≤ rank M T + rank M G := by
  have sub : G \ Y ⊆ T ∩ G := subset_inter inside sdiff_subset
  refine (Nat.add_le_add_right (rankMono sub) _).trans ?_
  apply ENat.natCast_le_natCast.mp
  rw [Nat.cast_add,Nat.cast_add,rankCast,rankCast,rankCast,rankCast,coe_union,coe_inter]
  exact M.eRk_inter_add_eRk_union_le _ _

/-- V denotes every projected request, including those already physically
present in S. The virtual cost counts only V labels removed outside G. -/
theorem virtualLoss (rk : M.eRank = n) (g : G ⊆ H)
    (span : M.E ⊆ M.closure (↑V ∪ (G : Set E))) {S : Finset E}
    (held : V \ H ⊆ S) :
    n - rank M ((H \ Y) ∪ S) ≤ (rank M G - rank M (G \ Y)) + ((Y \ G) ∩ V).card := by
  let T := (H \ Y) ∪ S
  let D := (Y \ G) ∩ V
  have cover : (↑V ∪ (G : Set E)) ⊆ (↑(T ∪ G) : Set E) ∪ D := by
    intro x hx
    rcases hx with hv|hG
    · by_cases hG : x ∈ G
      · exact Or.inl (mem_union_right _ hG)
      by_cases hy : x ∈ Y
      · exact Or.inr (mem_inter.mpr ⟨mem_sdiff.mpr ⟨hy,hG⟩,hv⟩)
      by_cases hh : x ∈ H
      · exact Or.inl (mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨hh,hy⟩)))
      exact Or.inl (mem_union_left _ (mem_union_right _ (held (mem_sdiff.mpr ⟨hv,hh⟩))))
    exact Or.inl (mem_union_right _ hG)
  have ub := (M.eRk_mono (span.trans (M.closure_subset_closure cover)))
  rw [eRk_ground,rk,M.eRk_closure_eq] at ub
  have cap := ub.trans (M.eRk_union_le_eRk_add_encard (↑(T ∪ G) : Set E) D)
  rw [Set.encard_coe_eq_coe_finsetCard,← rankCast,← Nat.cast_add,ENat.natCast_le_natCast] at cap
  have step := rankRecover (M := M) (G := G) (Y := Y) (T := T)
    ((sdiff_subset_sdiff g Subset.rfl).trans subset_union_left)
  change n - rank M T ≤ _ + D.card
  omega


theorem smallCoreTests (rk : M.eRank = n) (g : G ⊆ H)
    (loss : ∀ Y : Finset E, Y.card ≤ 2*k →
      100*rank M G ≤ 100*rank M (G \ Y) + 99*(Y ∩ G).card)
    (often : ∀ e ∈ H, n-n/100 ≤ freq R e)
    (span : ∀ j, M.E ⊆ M.closure (↑(C j) ∪ (G : Set E)))
    (held : ∀ j, C j \ H ⊆ S j) (avail : ∀ e ∈ H, freq C e ≤ freq R e)
    (sub : Y ⊆ H) (few : Y.card ≤ 2*k) :
    (∑ j, (n - rank M ((H \ Y) ∪ S j))) ≤ ∑ e ∈ Y, freq R e := by
  let d := rank M G - rank M (G \ Y)
  have cost : 100*d ≤ 99*(Y ∩ G).card := by
    unfold d
    have := loss Y few
    omega
  have pay : n*d ≤ supply (pool R) label (Y ∩ G) := by
    rw [poolSupply]
    have left := sum_le_sum (s := Y ∩ G) fun e he => often e (g (mem_inter.mp he).2)
    rw [sum_const,Nat.nsmul_eq_mul] at left
    nlinarith only [left, Nat.mul_le_mul_left n cost,
      Nat.mul_le_mul_left (Y ∩ G).card (show 99*n ≤ 100*(n-n/100) by omega)]
  have v : (∑ j, ((Y \ G) ∩ C j).card) ≤ supply (pool R) label (Y \ G) := by
    rw [sumFrequency,poolSupply]
    exact sum_le_sum (fun e he => avail e (sub (mem_sdiff.mp he).1))
  have all := sum_le_sum (s := univ) (fun j _ => virtualLoss (Y := Y) rk g (span j) (held j))
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at all
  rw [← poolSupply,← splitSupply (pool R) label Y G]
  exact all.trans (Nat.add_le_add pay v)

end RotaHighGirth.Growing
