module
public import RotaHighGirth.ERepairBatch

/-! Distinct losses create a separated family at either the target or a
receiver. At a receiver with 2k losses the original column must be a
basis and one resulting hyperplane misses at least half the supply. -/
@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.ESpread
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k c h r P D b A C : ℕ}
  {B S : Fin n → Finset E} {O G G₀ V : Fin n → Fin n → E}
  {L : Fin n → Finset (Fin n)} {X Y : Fin n} {Z I : Finset (Fin n)}

variable {T Q : Finset E} {x y : E} {U : Fin n → Grid n E}

theorem receiverLoss (hx : x ∈ Q) (sub : (T : Set E) ⊆ M.E)
    (eq : T = insert y (Q.erase x)) (drop : rank M T < rank M Q) :
    rank M T + 1 = rank M Q ∧ Essential M Q x ∧ x ∉ M.closure T ∧
      M.closure T = M.closure (Q.erase x) := by
  subst T
  obtain ⟨a,b⟩ := rankSwapLower (M:=M) hx y
  have ess : Essential M Q x := by_contra fun no => by rw [rankErase hx no] at a; omega
  have inside : y ∈ M.closure (Q.erase x) := by
    by_contra out
    rw [rankInsert (sub (mem_insert_self ..)) out] at drop
    omega
  have eq : M.closure (insert y (Q.erase x) : Finset E) = M.closure (Q.erase x) := by
    rw [coe_insert,closure_insert_eq_of_mem_closure inside]
  exact ⟨by omega,ess,by rw [eq];exact ess.2,eq⟩

theorem targetLoss (hx : x ∈ Q) (sub : (T : Set E) ⊆ M.E)
    (eq : T = insert y (Q.erase x)) (out : y ∉ M.closure Q) (low : rank M T ≤ rank M Q) :
    rank M T = rank M Q ∧ Essential M Q x ∧ x ∉ M.closure T := by
  subst T
  have gy : y ∈ M.E := sub (mem_insert_self ..)
  have ne : y ∉ M.closure (Q.erase x) := fun h => out (M.closure_subset_closure
    (coe_subset.mpr (erase_subset ..)) h)
  have h := rankInsert gy ne
  have := (rankSwapLower (M:=M) hx y).2
  have ess : Essential M Q x := by_contra fun no => by rw [rankErase hx no] at h;omega
  refine ⟨by omega,ess,?_⟩
  intro hit
  have rise := rankInsert gy out
  have le : rank M (insert y Q) ≤ rank M (insert y (Q.erase x)) := by
    apply ENat.natCast_le_natCast.mp
    rw [rankCast,rankCast,← M.eRk_closure_eq (↑(insert y (Q.erase x) : Finset E) : Set E)]
    apply M.eRk_mono
    have gx : x ∈ M.E := M.closure_subset_ground _ hit
    have g : (↑(insert y (Q.erase x) : Finset E) : Set E) ⊆ M.E := sub
    have union : insert y Q = insert x (insert y (Q.erase x)) := by rw [insert_comm x,insert_erase hx]
    conv_lhs => rw [union,coe_insert]
    exact Set.insert_subset hit (M.subset_closure _ g)
  omega

theorem lossFamily (rk : M.eRank = n)
    (lost gain : Fin n → E) (Q : Fin n → Finset E)
    (distinct : Set.InjOn lost ↑I)
    (common : ∀ i ∈ I, ∀ j ∈ I, lost i ∈ Q j)
    (eq : ∀ i ∈ I, cols (U i) X = insert (gain i) ((Q i).erase (lost i)))
    (gr : ∀ i ∈ I, (↑(Q i) : Set E) ⊆ M.E)
    (gu : ∀ i ∈ I, (↑(cols (U i) X) : Set E) ⊆ M.E)
    (miss : ∀ i ∈ I, lost i ∉ M.closure (cols (U i) X)) :
    Separated M I U X := by
  apply separatedOfLoss rk lost (fun i hi => gr i hi (common i hi i hi)) miss
  intro i hi j hj ne
  apply M.subset_closure _ (gu j hj)
  rw [eq j hj]
  exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => ne (distinct hi hj h),common i hi j hj⟩)

theorem terminalReceiver (p : Setting M B O L G₀ k c P D b A C)
    (size : I.card = 2*k) (pg : Proper B V) (proper : ∀ i ∈ I, Proper B (U i))
    (lost gain : Fin n → E) (distinct : Set.InjOn lost ↑I)
    (mem : ∀ i ∈ I, lost i ∈ cols V X)
    (eq : ∀ i ∈ I, cols (U i) X = insert (gain i) ((cols V X).erase (lost i)))
    (drop : ∀ i ∈ I, rank M (cols (U i) X) < rank M (cols V X)) :
    ∃ i ∈ I, rank M (cols (U i) X) + 1 = n ∧
      c*n ≤ 2*∑ l, ((B l).filter fun x => x ∉ M.closure (cols (U i) X)).card := by
  have loss (i) (hi : i ∈ I) :=
    receiverLoss (mem i hi) ((proper i hi).ground p.rows X) (eq i hi) (drop i hi)
  have pk := p.pos
  have base : M.IsBase (cols V X) := by
    apply baseOfSize p.rk (pg.size X)
    by_contra bad
    have dep := (not_indep_iff (pg.ground p.rows X)).mp bad
    have := Growing.essentialBound p.hg dep I lost distinct (fun i hi => (loss i hi).2.1)
    rw [pg.size] at this
    omega
  let out := fun i x => x ∉ M.closure (cols (U i) X)
  have per (l : Fin n) (_ : l ∈ univ) :
      (B l \ cols V X).card*k ≤ ∑ i ∈ I, ((B l).filter (out i)).card := by
    rw [← countEdges (B l) I (fun x i => out i x)]
    apply le_trans _ (sum_le_sum_of_subset (show B l \ cols V X ⊆ B l from sdiff_subset))
    rw [← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    obtain ⟨a,g⟩ := mem_sdiff.mp hx
    let R := I.filter fun i => x ∈ M.closure (cols (U i) X)
    have cap := Growing.twoExceptions p.rk p.hg base ((p.rows l).subset_ground a) g R lost
      (distinct.mono (coe_subset.mpr (filter_subset ..)))
      (fun i hi => mem i (mem_filter.mp hi).1)
      (fun i hi => by
        obtain ⟨h,f⟩ := mem_filter.mp hi
        rwa [← (loss i h).2.2.2])
    have h := card_filter_add_card_filter_not (s:=I) (fun i => x ∈ M.closure (cols (U i) X))
    unfold R at cap
    unfold out
    omega
  obtain ⟨F,S,sup⟩ := p.supply X
  have spread := (sup.spread (cols V X) (pg.size X).le).trans
    (sum_le_sum (s:=univ) fun i _ => card_le_card (sdiff_subset_sdiff
      (show S i ⊆ B i from fun _ h => (mem_inter.mp (sup.inside i h)).1) (Subset.refl _)))
  have total := sum_le_sum per
  rw [← sum_mul,sum_comm] at total
  obtain ⟨i,hi,high⟩ := exists_max_image I (fun i => ∑ l, ((B l).filter (out i)).card)
    (card_pos.mp (by omega))
  have max := sum_le_sum high
  rw [sum_const,smul_eq_mul,size] at max
  refine ⟨i,hi,(loss i hi).1.trans ((rank_indep.mpr base.indep).trans (pg.size X)),?_⟩
  apply le_of_mul_le_mul_right _ pk
  apply ((Nat.mul_le_mul_right k spread).trans total).trans
  apply max.trans_eq
  unfold out
  ring

end RotaHighGirth.Growing.ESpread
