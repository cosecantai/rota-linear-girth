module
public import RotaHighGirth.ERepairMoves
public import RotaHighGirth.ExteriorSupply

/-! Rank bounds for alternative grids. The private lost label of each
alternative drops the intersection rank by one when that alternative
is added to a subfamily. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

variable {F : Finset E} {U : Fin n → Grid n E}

theorem inactiveBound (hg : Girth M n k) (pg : Proper B G)
    (rows : ∀ i, M.IsBase (B i)) (low : rank M (cols G X) < n) :
    (univ.filter fun i => Essential M (cols G X) (G X i)).card < k := by
  have dep : M.Dep (cols G X) :=
    (not_indep_iff (pg.ground rows _)).mp (fun ind => low.ne ((rank_indep.mpr ind).trans (pg.size X)))
  have h := Growing.essentialBound hg dep
    (univ.filter fun i => Essential M (cols G X) (G X i)) (G X)
    (pg.injective X).injOn (fun i hi => (mem_filter.mp hi).2)
  rw [pg.size] at h
  omega

def Width (M : Matroid E) (I : Finset (Fin n)) (U : Fin n → Grid n E) (X : Fin n) (h : ℕ) :=
  ∀ J : Finset E, (∀ i ∈ I, (J : Set E) ⊆ M.closure (cols (U i) X)) →
    rank M J + h ≤ n

def Separated (M : Matroid E) (I : Finset (Fin n)) (U : Fin n → Grid n E) (X : Fin n) :=
  ∀ J ⊆ I, Width M J U X J.card

omit [DecidableEq E] in
theorem rankCap (rk : M.eRank = n) (F : Finset E) : rank M F ≤ n := by
  apply ENat.natCast_le_natCast.mp
  rw [rankCast,← rk]
  exact M.eRk_le_eRank _

theorem separatedOfLoss (rk : M.eRank = n) (x : Fin n → E)
    (ground : ∀ i ∈ I, x i ∈ M.E)
    (miss : ∀ i ∈ I, x i ∉ M.closure (cols (U i) X))
    (common : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → x i ∈ M.closure (cols (U j) X)) :
    Separated M I U X := by
  intro J sub
  induction J using Finset.induction_on with
  | empty => exact fun F _ => by simpa using rankCap rk F
  | @insert i J fresh ih =>
    intro F all
    have hi := sub (mem_insert_self i J)
    have ne : x i ∉ M.closure F := fun h => miss i hi (by
      have q := M.closure_subset_closure (all i (mem_insert_self i J)) h
      simpa using q)
    have old : J ⊆ I := (subset_insert ..).trans sub
    have q := ih old (insert (x i) F) (by
      intro j hj
      rw [coe_insert]
      exact Set.insert_subset (common i hi j (old hj) (by rintro rfl;contradiction))
        (all _ (mem_insert_of_mem hj)))
    rw [rankInsert (ground i hi) ne] at q
    rw [card_insert_of_notMem fresh]
    omega

omit [DecidableEq E] in
theorem lowCard (hg : Girth M n k) (sub : (F : Set E) ⊆ M.E)
    (low : rank M F < n-k) : F.card ≤ n := by
  by_contra! bad
  obtain ⟨T,ht,size⟩ := exists_subset_card_eq (show n-k ≤ F.card by omega)
  have ind := smallIndep hg ((coe_subset.mpr ht).trans sub) size.le
  have le : rank M T ≤ rank M F := by
    apply ENat.natCast_le_natCast.mp
    rw [rankCast,rankCast]
    exact M.eRk_mono (coe_subset.mpr ht)
  rw [rank_indep.mpr ind] at le
  omega

theorem ordinarySupply (sup : ExteriorSupply M B O L k P c X F S)
    (hg : Girth M n k) (rows : ∀ i, M.IsBase (B i))
    (width : Width M I U X h) (pos : 0 < h) (large : P*h ≤ c)
    (proper : ∀ i ∈ I, Proper B (U i)) (locked : ∀ i ∈ I, Keeps L O (U i)) :
    P*n*h ≤ ∑ i, ((S i).filter fun x =>
      ∃ j ∈ I, x ∉ M.closure (cols (U j) X)).card := by
  let J := F.filter fun x => x ∈ M.E ∧ ∀ j ∈ I, x ∈ M.closure (cols (U j) X)
  let T := (L X).image (O X)
  have sub : J ⊆ F := filter_subset _ _
  have lower := width (J ∪ T) (by
    intro j hj x hx
    rcases mem_union.mp hx with h|h
    · exact (mem_filter.mp h).2.2 j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    rw [← locked j hj X hi]
    exact M.subset_closure _ ((proper j hj).ground rows X) (mem_image_of_mem _ (mem_univ i)))
  have bound : rank M J + rank M (F ∪ T) ≤ rank M F + rank M (J ∪ T) := by
    apply ENat.natCast_le_natCast.mp
    rw [Nat.cast_add,Nat.cast_add,rankCast,rankCast,rankCast,rankCast,coe_union,coe_union]
    have eq : (F : Set E) ∪ ((J : Set E) ∪ T) = (F : Set E) ∪ T := by
      rw [← Set.union_assoc,Set.union_eq_self_of_subset_right (coe_subset.mpr sub)]
    have q := M.eRk_inter_add_eRk_union_le F ((J : Set E) ∪ T)
    rw [eq] at q
    exact (add_le_add_left (M.eRk_mono (Set.subset_inter (coe_subset.mpr sub)
      Set.subset_union_left)) _).trans q
  rw [show rank M (F ∪ T) = n from sup.span] at bound
  have pay : P*n*h ≤ ∑ i, (S i \ J).card := by
    by_cases high : n-k ≤ rank M J
    · exact (Nat.mul_le_mul_left _ (by omega : h ≤ rank M F-rank M J)).trans
        (sup.robust J sub (by omega) high)
    have size := lowCard hg (F:=J) (fun _ hx => (mem_filter.mp hx).2.1) (not_le.mp high)
    rw [mul_right_comm]
    exact (Nat.mul_le_mul_right _ large).trans (sup.spread J size)
  apply pay.trans
  apply sum_le_sum
  intro i _
  apply card_le_card
  intro x hx
  obtain ⟨a,b⟩ := mem_sdiff.mp hx
  refine mem_filter.mpr ⟨a,?_⟩
  by_contra! bad
  obtain ⟨bi,fi⟩ := mem_inter.mp (sup.inside i a)
  exact b (mem_filter.mpr ⟨fi,(rows i).subset_ground bi,bad⟩)

end RotaHighGirth.Growing.ESpread
