module

public import RotaHighGirth.GrowingProject
public import RotaHighGirth.Pencil
public import RotaHighGirth.GrowingReserve

@[expose] public section
namespace RotaHighGirth.Growing

open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
variable {B : Fin n → Finset E}

omit [DecidableEq E] in
/-- Intersecting with a flat that omits a point costs at least one rank. -/
private theorem dropAtFlat {F H : Set E} (g : F ⊆ M.E) (closed : M.closure H = H)
    (miss : ¬ F ⊆ H) : M.eRk (F ∩ H) + 1 ≤ M.eRk F := by
  obtain ⟨x,hx,hout⟩ := Set.not_subset.mp miss
  have hx' : x ∈ M.E \ M.closure (F ∩ H) :=
    ⟨g hx, fun bad => hout (closed ▸ M.closure_subset_closure Set.inter_subset_right bad)⟩
  rw [← eRk_insert_eq_add_one hx']
  exact M.eRk_mono (Set.insert_subset hx Set.inter_subset_left)

/-- A general version for a lower bound on the number of occurrences
outside each set of at most n used labels. The dense threshold is b / a. -/
theorem denseCoreFromRank (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (lower : ∀ T ⊆ univ.biUnion B, n ≤ T.card → ((n-k : ℕ) : ℕ∞) ≤ M.eRk T) (a b : ℕ)
    (spread : ∀ T ⊆ univ.biUnion B, T.card ≤ n →
      (k+1)*b ≤ (∑ i, (B i \ T).card) * a) :
    ∃ F : Set E, F ⊆ M.E ∧ ((n-k : ℕ) : ℕ∞) ≤ M.eRk F ∧
      ∀ H : Set E, M.closure H = H → (∑ i, away (B i) H) * a < b → F ⊆ H := by
  let cost (F : Set E) := (∑ i, away (B i) F) * a
  let good (j : ℕ) := ∃ F : Set E, F ⊆ M.E ∧ M.eRk F + j ≤ n ∧
    (cost F ≤ j*b) ∧ (0 < j → cost F < j*b) ∧ (j = 0 → F = M.E)
  let states := (range (k+2)).filter good
  have start : 0 ∈ states := by
    have zero (i : Fin n) : away (B i) M.E = 0 := by
      apply card_eq_zero.mpr
      exact eq_empty_iff_forall_notMem.mpr fun e he =>
        (mem_filter.mp he).2 ((rows i).subset_ground (mem_filter.mp he).1)
    refine mem_filter.mpr ⟨by simp, M.E, Set.Subset.rfl, ?_, ?_, by simp, by simp⟩
    · simp [rk]
    simp [cost, zero]
  obtain ⟨j,memj,maxj⟩ := exists_max_image states id ⟨0,start⟩
  obtain ⟨hj,F,gF,drop,paid,strict,initial⟩ := mem_filter.mp memj
  have top : j ≤ k+1 := Nat.le_of_lt_succ (mem_range.mp hj)
  have rank : ((n-k : ℕ) : ℕ∞) ≤ M.eRk F := by
    by_contra! low
    let T := (univ.biUnion B).filter fun e => e ∈ F
    have sub : (T : Set E) ⊆ F := fun _ h => (mem_filter.mp h).2
    have small : T.card ≤ n := by
      by_contra! bad
      exact low.not_ge ((lower T (filter_subset _ _) bad.le).trans (M.eRk_mono sub))
    have row (i : Fin n) : (B i \ T).card ≤ away (B i) F := by
      apply card_le_card
      intro e he
      obtain ⟨h,ht⟩ := mem_sdiff.mp he
      exact mem_filter.mpr ⟨h, fun hef => ht (mem_filter.mpr
        ⟨mem_biUnion.mpr ⟨i, mem_univ i, h⟩, hef⟩)⟩
    have expense : (k+1)*b ≤ cost F :=
      (spread T (filter_subset _ _) small).trans
        (Nat.mul_le_mul_right _ (sum_le_sum fun i _ => row i))
    by_cases pos : 0 < j
    · exact (strict pos).not_ge ((Nat.mul_le_mul_right _ top).trans expense)
    have z : j = 0 := by omega
    rw [initial z, eRk_ground, rk] at low
    exact low.not_ge (ENat.natCast_le_natCast.mpr (Nat.sub_le _ _))
  have bound : j ≤ k := by
    have h := (add_le_add_left rank (j : ℕ∞)).trans drop
    rw [← ENat.natCast_add, ENat.natCast_le_natCast] at h
    omega
  refine ⟨F, gF, rank, ?_⟩
  intro H closed dense
  by_contra miss
  have rising : cost (F ∩ H) < (j+1)*b := by
    have s := sum_le_sum (s := univ) (fun i _ => awayUnion (A := B i) F H)
    rw [sum_add_distrib] at s
    unfold cost at paid ⊢
    rw [Nat.add_mul, one_mul]
    exact (Nat.mul_le_mul_right a s).trans_lt (by rw [Nat.add_mul]; exact Nat.add_lt_add_of_le_of_lt paid dense)
  have step : M.eRk (F ∩ H) + ((j+1 : ℕ) : ℕ∞) ≤ n := by
    rw [ENat.natCast_add, Nat.cast_one, add_comm (j : ℕ∞), ← add_assoc]
    exact (add_le_add_left (dropAtFlat gF closed miss) _).trans drop
  have mem : j+1 ∈ states :=
    mem_filter.mpr ⟨mem_range.mpr (by omega), F ∩ H, Set.inter_subset_left.trans gF,
      step, rising.le, (fun _ => rising), by simp⟩
  exact (Nat.lt_succ_self j).not_ge (maxj _ mem)

/-- A general version for a lower bound on the number of occurrences
outside each set of at most n used labels. The dense threshold is b / a. -/
theorem denseCoreOfSpread (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (a b : ℕ)
    (spread : ∀ T ⊆ univ.biUnion B, T.card ≤ n →
      (k+1)*b ≤ (∑ i, (B i \ T).card) * a) :
    ∃ F : Set E, F ⊆ M.E ∧ ((n-k : ℕ) : ℕ∞) ≤ M.eRk F ∧
      ∀ H : Set E, M.closure H = H → (∑ i, away (B i) H) * a < b → F ⊆ H := by
  apply denseCoreFromRank rk rows _ a b spread
  intro T ht big
  have g : (T : Set E) ⊆ M.E := by
    intro e he
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp (ht he)
    exact (rows i).subset_ground hi
  simpa only [min_eq_right ((Nat.sub_le n k).trans big)] using projectRankLower hg g

/-- Part G, initial reservation. In the occurrence matroid each token is
in exactly one row. No girth or simplicity assumption is used. -/
theorem lossReservation (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (sep : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (loss : ∀ A ⊆ univ.biUnion B, A.card = n → ((n-k : ℕ) : ℕ∞) ≤ M.eRk A)
    (pos : 1 ≤ k) (width : 36*k ≤ n) :
    ∃ (O : Fin n → Fin n → E) (L : Fin n → Finset (Fin n)),
      (∀ i, univ.image (fun j => O j i) = B i) ∧
      (∀ j, (L j).card ≤ k) ∧ (∀ i, (univ.filter fun j => i ∈ L j).card ≤ k) ∧
      (∀ j, Set.InjOn (O j) ↑(L j)) ∧
      ∀ j, ∀ H : Set E, M.closure H = H →
        4*(k+1)*(∑ i, away (B i) H) ≤ n*n →
        (↑((L j).image (O j)) : Set E) ⊆ H → M.E ⊆ H := by
  have lower (T : Finset E) (sub : T ⊆ univ.biUnion B) (big : n ≤ T.card) :
      ((n-k : ℕ) : ℕ∞) ≤ M.eRk T := by
    obtain ⟨A,hA,sz⟩ := exists_subset_card_eq big
    exact (loss A (hA.trans sub) sz).trans (M.eRk_mono (coe_subset.mpr hA))
  have spread (T : Finset E) (_ : T ⊆ univ.biUnion B) (sz : T.card ≤ n) :
      (k+1)*(n*n) ≤ (∑ i, (B i \ T).card) * (2*(k+1)) := by
    have dis : (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint
        (fun i => B i ∩ T) :=
      fun i _ j _ ne => (sep i j ne).mono inter_subset_left inter_subset_left
    have cnt : (∑ i, (B i ∩ T).card) ≤ n := by
      rw [← card_biUnion dis]
      exact (card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)).trans sz
    have total := sum_congr (s₁ := univ) rfl (fun i _ =>
      (card_sdiff_add_card_inter (B i) T).trans (baseSize rk (rows i)))
    rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,Nat.nsmul_eq_mul] at total
    have big : 2*n ≤ n*n := Nat.mul_le_mul_right n (by omega)
    rw [mul_comm (k+1), ← mul_assoc _ 2 (k+1)]
    exact Nat.mul_le_mul_right _ (by omega)
  obtain ⟨F,_,high,core⟩ := denseCoreFromRank rk rows lower (2*(k+1)) (n*n) spread
  obtain ⟨O,L,arr,col,row,inj,span⟩ := reserve rk rows pos width high
  refine ⟨O,L,arr,col,row,inj,?_⟩
  intro j H closed cost inside
  have sub : F ⊆ H := by
    apply core H closed
    have hn : 0 < n*n := Nat.mul_pos (by omega) (by omega)
    rw [mul_assoc,mul_comm (k+1)] at cost
    rw [mul_left_comm]
    omega
  exact (span j).trans ((M.closure_subset_closure (Set.union_subset inside sub)).trans closed.subset)

/-- Dense core for multiplicity at most half. The scale condition on n
is used downstream for the rectangular packing and for switches. -/
theorem denseCore (rk : M.eRank = n) (rows : ∀ i, M.IsBase (B i))
    (hg : Girth M n k) (hk : 1 ≤ k) (cap : ∀ e, freq B e ≤ n/2) :
    ∃ F : Set E, F ⊆ M.E ∧ ((n-k : ℕ) : ℕ∞) ≤ M.eRk F ∧
      ∀ H : Set E, M.closure H = H → (∑ i, away (B i) H) * (4*k) < n*n → F ⊆ H := by
  apply denseCoreOfSpread rk rows hg (4*k) (n*n)
  intro T _ small
  have row (i : Fin n) : (B i \ T).card + (T.filter fun e => e ∈ B i).card = n := by
    rw [filter_mem_eq_inter, inter_comm, card_sdiff_add_card_inter, baseSize rk (rows i)]
  have total := sum_congr (s₁ := univ) rfl (fun i _ => row i)
  rw [sum_add_distrib, countEdges univ T (fun i e => e ∈ B i),
    sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at total
  have bound : (∑ e ∈ T, freq B e) ≤ T.card * (n/2) := by
    simpa only [sum_const, Nat.nsmul_eq_mul] using
      (sum_le_sum (s := T) (fun e _ => cap e))
  have le : 2 * (∑ e ∈ T, freq B e) ≤ n*n := by
    calc
      _ ≤ 2 * (T.card * (n/2)) := Nat.mul_le_mul_left _ bound
      _ = T.card * (2*(n/2)) := by ring
      _ ≤ _ := Nat.mul_le_mul small (by omega)
  unfold freq at le
  have half : n*n ≤ 2 * (∑ i, (B i \ T).card) := by omega
  calc
    _ ≤ (2*k) * (2 * (∑ i, (B i \ T).card)) := Nat.mul_le_mul (by omega) half
    _ = _ := by ring

end RotaHighGirth.Growing
