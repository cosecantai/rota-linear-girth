module

public import RotaHighGirth.GrowingGeometry
public import RotaHighGirth.Reverse

@[expose] public section
namespace RotaHighGirth.Growing
open Finset Matroid
open scoped Classical

variable {E : Type*} [DecidableEq E] {M : Matroid E} {n k : ℕ}

/-- For a fixed incoming label at most k deletions of the good column
leave it in the resulting hyperplane. -/
theorem offDiagonal (rk : M.eRank = n) (hg : Girth M n k) (F : Active M n) {x : E}
    (hx : x ∈ F.I) :
    (F.I.filter fun i => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))).card ≤ k := by
  let S := F.I.filter fun i => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))
  have sub : insert x S ⊆ F.I := insert_subset hx (filter_subset _ _)
  have hx' := mem_sdiff.mp (F.src hx)
  have small := Growing.twoExceptions rk hg F.base (F.ground hx'.1) hx'.2 (insert x S)
    F.b (F.inj.mono (coe_subset.mpr sub))
    (fun i hi => (mem_sdiff.mp (F.dst i (sub hi))).1)
    (by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact F.transfer _ hx
      · exact (mem_filter.mp hi).2.2)
  rw [card_insert_of_notMem (show x ∉ S by simp [S])] at small
  change S.card ≤ k
  omega

/-- Select the switch for the reversal in §II.4 by averaging. -/
theorem reverseIndex (rk : M.eRank = n) (hg : Girth M n k) (F : Active M n) (ne : F.I.Nonempty) :
    ∃ i ∈ F.I, (F.I.filter fun x => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))).card ≤ k := by
  apply exists_le_of_sum_le ne
  rw [countEdges]
  exact sum_le_sum fun _ h => offDiagonal rk hg F h

/-- One choice of the new bad column loses at most 2k+1 original paths
to the chosen path, the closure test, and the new coloops. -/
theorem remaining (rk : M.eRank = n) (hg : Girth M n k) (F : Active M n) (ne : F.I.Nonempty) :
    ∃ i ∈ F.I, (F.I \ F.eligible i).card ≤ 2*k+1 := by
  obtain ⟨i,hi,hex⟩ := reverseIndex rk hg F ne
  let L := F.I.filter fun x => Essential M (F.moved i) (F.b x)
  let W := F.I.filter fun x => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))
  have small : L.card ≤ k := by
    have := Growing.essentialBound hg (F.movedDep hi) L F.b
      (F.inj.mono (coe_subset.mpr (filter_subset _ _))) (fun _ h => (mem_filter.mp h).2)
    have := F.movedSize rk hi
    omega
  have sub : F.I \ F.eligible i ⊆ insert i (W ∪ L) := by
    intro x hx
    obtain ⟨hxI,hbad⟩ := mem_sdiff.mp hx
    by_cases h : i = x
    · simp [h]
    apply mem_insert_of_mem
    by_cases he : x ∈ M.closure (F.B.erase (F.b i))
    · exact mem_union_left _ (mem_filter.mpr ⟨hxI,h,he⟩)
    apply mem_union_right
    exact mem_filter.mpr ⟨hxI,by
      by_contra H
      exact hbad (mem_filter.mpr ⟨hxI,h,he,H⟩)⟩
  refine ⟨i,hi, (card_le_card sub).trans ((card_insert_le ..).trans ?_)⟩
  change W.card ≤ k at hex
  have := card_union_le W L
  omega

/-- Transport the path count, the simultaneous omissions and the distance
to C when the first two columns exchange their roles. -/
theorem reverseBounds (rk : M.eRank = n) (F : Active M n) {i : E}
    {F' : Active M n} (rev : F.ReverseAt i F') (loss : (F.I \ F.eligible i).card ≤ 2*k+1)
    {C : Finset E} (size : C.card = n) :
    F.I.card ≤ F'.I.card + (2*k+1) ∧ (F.missing C).card ≤ (F'.missing C).card + (2*k+1) ∧
      F.I.card ≤ (C \ F.B).card + (C \ F'.B).card + 1 := by
  have sub : F.eligible i ⊆ F.I := filter_subset _ _
  constructor
  · rw [rev.paths,card_image_iff.mpr (F.inj.mono (coe_subset.mpr sub))]
    have := card_sdiff_add_card_eq_card sub
    omega
  constructor
  · let T := F.missing C ∩ F.eligible i
    have subT : T ⊆ F.eligible i := inter_subset_right
    have m : T.image F.b ⊆ F'.missing C := by
      intro b hb
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hb
      have he := subT hx
      have h := (mem_filter.mp (mem_inter.mp hx).1).2
      refine mem_filter.mpr ⟨?_,h.2,?_⟩
      · rw [rev.paths]; exact mem_image_of_mem _ he
      · rw [rev.endpts x he]; exact h.1
    have hcard := card_le_card m
    rw [card_image_iff.mpr (F.inj.mono (coe_subset.mpr (subT.trans sub)))] at hcard
    have omitBound : (F.missing C \ F.eligible i).card ≤ 2*k+1 :=
      (card_le_card (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _))).trans loss
    have := card_sdiff_add_card_inter (F.missing C) (F.eligible i)
    dsimp [T] at hcard
    omega
  · have subI : F.I ⊆ insert i ((C \ F.B) ∪ (F'.B \ C)) := by
      intro x hx
      by_cases ne : x = i
      · simp [ne]
      obtain ⟨ha,hb⟩ := mem_sdiff.mp (F.src hx)
      apply mem_insert_of_mem
      by_cases hc : x ∈ C
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hc,hb⟩)
      · apply mem_union_right
        rw [rev.second]
        exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_erase.mpr ⟨ne,ha⟩),hc⟩
    have le := (card_le_card subI).trans (card_insert_le ..)
    have u := card_union_le (C \ F.B) (F'.B \ C)
    rw [card_sdiff_comm ((baseSize rk F'.base).trans size.symm)] at u
    omega

/-- The allowed second transfers of §II.5. X indexes just those jointly
omitted pairs whose paths to C avoid the frozen cells. The first transfer
family is F.I. The active field accounts for at most 2k forbidden paths
and k outgoing coloops after each first transfer. -/
structure Branches (F : Active M n) (C : Finset E) (k : ℕ) where
  X : Finset E
  missing : X ⊆ F.missing C
  J : E → Finset E
  R : E → Finset (Fin n)
  Q : E → E → Finset (Fin n)
  y : E → E
  z : E → E → E
  groundC : (C : Set E) ⊆ M.E
  sizeC : C.card = n
  rdisj : (X : Set E).PairwiseDisjoint R
  qdisj : ∀ i ∈ F.I, (J i : Set E).PairwiseDisjoint (Q i)
  diag : ∀ x ∈ X, ¬Disjoint (F.P x) (R x)
  ydst : ∀ x ∈ X, y x ∈ C \ F.A
  yinj : Set.InjOn y X
  jdst : ∀ i ∈ F.I, J i ⊆ C \ F.moved i
  jsrc : ∀ i ∈ F.I, ∀ c ∈ J i, z i c ∈ F.moved i \ C
  active : ∀ i ∈ F.I,
    (C.filter fun c => c ∉ M.closure (F.B.erase (F.b i))).card ≤ (J i).card + 3*k
  bad : M.Dep C → ∀ i ∈ F.I, ∀ c ∈ J i, Essential M C c
  second : M.IsBase C → ∀ i ∈ F.I, ∀ c ∈ J i, z i c ∈ M.closure (C.erase c)
  blockP : ∀ i ∈ F.I, ∀ x ∈ F.I, i ≠ x →
    x ∉ M.closure (F.B.erase (F.b i)) → ¬Essential M (F.moved i) (F.b x) → F.b x ∈ F.K i x
  blockR : M.IsBase C → ∀ i ∈ F.I, ∀ c ∈ J i, ∀ x ∈ X,
    Disjoint (F.P i) (R x) → Disjoint (Q i c) (R x) → y x ≠ F.b i →
    x ∉ M.closure (C.erase c) → ¬Essential M (insert (z i c) (C.erase c)) (y x) →
    y x ∈ F.K i x

private theorem meetings {I X : Type*} {s : Finset I} {t : Finset X}
    {P : I → Finset (Fin n)} {R : X → Finset (Fin n)}
    (hp : (s : Set I).PairwiseDisjoint P) (hr : (t : Set X).PairwiseDisjoint R) :
    (∑ i ∈ s, (t.filter fun x => ¬Disjoint (P i) (R x)).card) ≤ n := by
  have one (i : I) : (t.filter fun x => ¬Disjoint (P i) (R x)).card ≤ (P i).card := by
    let W := fun x => R x ∩ P i
    let U := t.filter fun x => ¬Disjoint (P i) (R x)
    have dis : (U : Set X).PairwiseDisjoint W := by
      intro x hx y hy hne
      exact (hr (mem_filter.mp hx).1 (mem_filter.mp hy).1 hne).mono
        inter_subset_left inter_subset_left
    calc
      _ = ∑ _x ∈ U, (1 : ℕ) := by simp [U]
      _ ≤ ∑ x ∈ U, (W x).card := by
        apply sum_le_sum
        intro x hx
        obtain ⟨r,rp,rx⟩ := not_disjoint_iff.mp (mem_filter.mp hx).2
        exact card_pos.mpr ⟨r,mem_inter.mpr ⟨rx,rp⟩⟩
      _ = (U.biUnion W).card := (card_biUnion dis).symm
      _ ≤ _ := card_le_card (biUnion_subset.mpr fun _ _ => inter_subset_right)
  apply (sum_le_sum (fun i _ => one i)).trans
  rw [← card_biUnion hp]
  simpa using card_le_univ (s.biUnion P)

namespace Branches
variable {F : Active M n} {C : Finset E} (D : Branches F C k)

def total := ∑ i ∈ F.I, (D.J i).card

theorem Jsize {i : E} (hi : i ∈ F.I) : (D.J i).card ≤ (C \ F.B).card + 1 := by
  have sub : D.J i ⊆ insert (F.b i) (C \ F.B) := by
    intro c hc
    obtain ⟨hcC,hout⟩ := mem_sdiff.mp (D.jdst _ hi hc)
    by_cases h : c = F.b i
    · simp [h]
    · exact mem_insert_of_mem (mem_sdiff.mpr ⟨hcC,
        fun hcB => hout (mem_insert_of_mem (mem_erase.mpr ⟨h,hcB⟩))⟩)
  exact (card_le_card sub).trans (card_insert_le ..)

/-- The lower bound for the total number of second transfers, §II.5. -/
theorem lower (rk : M.eRank = n) (hg : Girth M n k) :
    F.I.card * (C \ F.B).card ≤ D.total + k * (C \ F.B).card + F.I.card * (3*k) := by
  let P (i c : E) := c ∈ M.closure (F.B.erase (F.b i))
  have low (i : E) (hi : i ∈ F.I) :
      (C \ F.B).card ≤ (D.J i).card + 3*k + ((C \ F.B).filter (P i)).card := by
    have h := card_filter_add_card_filter_not (s := C \ F.B) (P i)
    have le : ((C \ F.B).filter fun c => ¬ P i c).card ≤ (D.J i).card + 3*k :=
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (D.active i hi)
    omega
  have high (c : E) (hc : c ∈ C \ F.B) : (F.I.filter fun i => P i c).card ≤ k := by
    obtain ⟨hcC,out⟩ := mem_sdiff.mp hc
    exact Growing.twoExceptions rk hg F.base (D.groundC hcC) out _ F.b
      (F.inj.mono (coe_subset.mpr (filter_subset _ _)))
      (fun i hi => (mem_sdiff.mp (F.dst i (mem_filter.mp hi).1)).1)
      (fun _ hi => (mem_filter.mp hi).2)
  have h := sum_le_sum low
  rw [sum_add_distrib, sum_add_distrib, countEdges, sum_const, sum_const,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul] at h
  have h' := sum_le_sum high
  rw [sum_const, Nat.nsmul_eq_mul, mul_comm _ k] at h'
  unfold total
  omega

/-- A dependent third column allows at most k second paths per first path. -/
theorem thirdBase (rk : M.eRank = n) (hg : Girth M n k)
    (many : F.I.card * k < D.total) : M.IsBase C := by
  apply baseOfSize rk D.sizeC
  by_contra bad
  have dep := (not_indep_iff D.groundC).mp bad
  have low (i : E) (hi : i ∈ F.I) : (D.J i).card ≤ k := by
    have := Growing.essentialBound hg dep (D.J i) id ((Set.injOn_id _)) (D.bad dep i hi)
    have := D.sizeC
    omega
  have le := sum_le_sum low
  simp only [sum_const,Nat.nsmul_eq_mul] at le
  exact many.not_ge le

private theorem firstFlat (rk : M.eRank = n) (hg : Girth M n k) :
    (∑ i ∈ F.I, (D.X.filter fun x => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))).card)
      ≤ D.X.card * k := by
  rw [countEdges]
  simpa using sum_le_sum (s := D.X) (fun x hx =>
    offDiagonal rk hg F (mem_filter.mp (D.missing hx)).1)

private theorem survivors (rk : M.eRank = n) (hg : Girth M n k) :
    (∑ i ∈ F.I, (D.X.filter fun x =>
      i ≠ x ∧ F.b x ∈ F.K i x ∧ D.y x ∈ F.K i x).card) ≤ D.X.card * k := by
  rw [countEdges]
  suffices le : ∀ x ∈ D.X, (F.I.filter fun i =>
      i ≠ x ∧ F.b x ∈ F.K i x ∧ D.y x ∈ F.K i x).card ≤ k by
    simpa using sum_le_sum le
  intro x hx
  obtain ⟨hxI,-,hxmiss⟩ := mem_filter.mp (D.missing hx)
  have hb := mem_sdiff.mp (F.dst x hxI)
  have hy := mem_sdiff.mp (D.ydst x hx)
  have ne : F.b x ≠ D.y x := fun h => hxmiss (h.symm ▸ hy.1)
  apply Growing.twoIntersections rk hg F.ground F.size (mem_sdiff.mp (F.src hxI)).1
    (F.base.subset_ground hb.1) (D.groundC hy.1) hb.2 hy.2 ne _ id F.b (Set.injOn_id _)
  · intro i hi
    exact mem_erase.mpr ⟨(mem_filter.mp hi).2.1,
      (mem_sdiff.mp (F.src (mem_filter.mp hi).1)).1⟩
  · exact fun _ hi => F.repair rk (mem_filter.mp hi).1 hxI
  · intro i hi
    have h := (mem_filter.mp hi).2.2
    exact Set.insert_subset h.1 (Set.singleton_subset_iff.mpr h.2)

private theorem secondFlat (rk : M.eRank = n) (hg : Girth M n k)
    (bc : M.IsBase C) (i : E) (hi : i ∈ F.I) :
    (∑ c ∈ D.J i, (D.X.filter fun x => x ∈ M.closure (C.erase c)).card)
      ≤ D.X.card * k := by
  rw [countEdges]
  suffices le : ∀ x ∈ D.X, ((D.J i).filter fun c => x ∈ M.closure (C.erase c)).card ≤ k by
    simpa using sum_le_sum le
  intro x hx
  obtain ⟨hxI,hxc,-⟩ := mem_filter.mp (D.missing hx)
  exact Growing.twoExceptions rk hg bc (F.ground (mem_sdiff.mp (F.src hxI)).1)
    hxc _ id (Set.injOn_id _) (fun _ h => (mem_sdiff.mp (D.jdst i hi (mem_filter.mp h).1)).1)
    (fun _ h => (mem_filter.mp h).2)

private theorem bad2 (bc : M.IsBase C) (i : E) (hi : i ∈ F.I)
    (c : E) (hc : c ∈ D.J i) : M.Dep (insert (D.z i c) (C.erase c) : Finset E) := by
  have ne := (mem_sdiff.mp (D.jsrc i hi c hc)).2
  have sub : (↑(C.erase c) : Set E) ⊆ ↑C := coe_subset.mpr (erase_subset _ _)
  rw [coe_insert,(bc.indep.subset sub).insert_dep_iff]
  exact ⟨D.second bc i hi c hc,fun h => ne (sub h)⟩

private noncomputable def fixedLoss (i : E) :=
  (D.X.filter fun x => ¬Disjoint (F.P i) (D.R x)).card +
  (D.X.filter fun x => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))).card +
  (D.X.filter fun x => i ≠ x ∧ F.b x ∈ F.K i x ∧ D.y x ∈ F.K i x).card

private noncomputable def variableLoss (i c : E) :=
  (D.X.filter fun x => ¬Disjoint (D.Q i c) (D.R x)).card +
  (D.X.filter fun x => x ∈ M.closure (C.erase c)).card

private theorem cover (rk : M.eRank = n) (hg : Girth M n k)
    (bc : M.IsBase C) (i : E) (hi : i ∈ F.I) (c : E) (hc : c ∈ D.J i) :
    D.X.card ≤ (1 + 2*k) + D.fixedLoss i + D.variableLoss i c := by
  let X := D.X
  let Z := insert (D.z i c) (C.erase c)
  let Y := X.filter fun x => D.y x = F.b i
  let L := X.filter fun x => Essential M (F.moved i) (F.b x)
  let T := X.filter fun x => Essential M Z (D.y x)
  have yc : Y.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact D.yinj (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have lc : L.card ≤ k := by
    have sub : L ⊆ F.I := (filter_subset _ _).trans (D.missing.trans (filter_subset _ _))
    have := Growing.essentialBound hg (F.movedDep hi) L F.b
      (F.inj.mono (coe_subset.mpr sub)) (fun _ h => (mem_filter.mp h).2)
    have := F.movedSize rk hi
    omega
  have tc : T.card ≤ k := by
    have hzc := (mem_sdiff.mp (D.jsrc i hi c hc)).2
    have hcc := (mem_sdiff.mp (D.jdst i hi hc)).1
    have hz : Z.card ≤ n := by
      rw [show Z = _ from rfl,card_insert_of_notMem (show D.z i c ∉ C.erase c by simp [hzc]),
        card_erase_of_mem hcc]
      have := D.sizeC
      have := card_pos.mpr (show C.Nonempty from ⟨c,hcc⟩)
      omega
    have := Growing.essentialBound hg (D.bad2 bc i hi c hc) T D.y
      (D.yinj.mono (coe_subset.mpr (filter_subset _ _))) (fun _ h => (mem_filter.mp h).2)
    dsimp [Z] at hz
    omega
  refine le_trans ?_ (Nat.add_le_add_right
    (Nat.add_le_add_right (show Y.card + L.card + T.card ≤ 1 + 2*k by omega) _) _)
  unfold Y L T X fixedLoss variableLoss
  simp only [card_filter, ← sum_add_distrib]
  rw [← sum_const_nat (f := fun _ : E => (1 : ℕ)) (s := D.X)
    (m := 1) (fun _ _ => rfl) |>.trans (mul_one _)]
  apply sum_le_sum
  intro x hx
  by_cases ey : D.y x = F.b i
  · rw [ite_eq_left ey]; omega
  by_cases el : Essential M (F.moved i) (F.b x)
  · rw [ite_eq_left el]; omega
  by_cases et : Essential M Z (D.y x)
  · rw [ite_eq_left et]; omega
  by_cases ep : Disjoint (F.P i) (D.R x)
  swap
  · rw [ite_eq_left ep]; omega
  by_cases eq : Disjoint (D.Q i c) (D.R x)
  swap
  · rw [ite_eq_left eq]; omega
  have ne : i ≠ x := by rintro rfl; exact D.diag _ hx ep
  by_cases ef : x ∈ M.closure (F.B.erase (F.b i))
  · rw [ite_eq_left (And.intro ne ef)]; omega
  by_cases eg : x ∈ M.closure (C.erase c)
  · rw [ite_eq_left eg]; omega
  have bp := D.blockP i hi x (mem_filter.mp (D.missing hx)).1 ne ef el
  have br := D.blockR bc i hi c hc x hx ep eq ey eg et
  rw [ite_eq_left (And.intro ne (And.intro bp br))]
  omega

/-- The three-column count in §II.5, retaining the total S. The proof sums
the seven discarded families and the surviving pairs separately. -/
theorem upper (rk : M.eRank = n) (hg : Girth M n k)
    (many : F.I.card * k < D.total) :
    D.X.card * D.total ≤ (1+2*k)*D.total +
      (n+2*(D.X.card*k))*((C \ F.B).card+1) +
      (n+D.X.card*k)*F.I.card := by
  let w := D.X.card
  let d := (C \ F.B).card
  have bc := D.thirdBase rk hg many
  have fixed : (∑ i ∈ F.I, D.fixedLoss i) ≤ n + 2*(w*k) := by
    simp only [fixedLoss,sum_add_distrib]
    dsimp [w]
    exact (Nat.add_le_add (Nat.add_le_add (meetings F.disj D.rdisj) (D.firstFlat rk hg))
      (D.survivors rk hg)).trans (by omega)
  have step (i : E) (hi : i ∈ F.I) :
      w * (D.J i).card ≤ (1+2*k) * (D.J i).card + D.fixedLoss i * (d+1) + (n+w*k) := by
    have variable' : (∑ c ∈ D.J i, D.variableLoss i c) ≤ n+w*k := by
      simp only [variableLoss,sum_add_distrib]
      exact Nat.add_le_add (meetings (D.qdisj i hi) D.rdisj) (D.secondFlat rk hg bc i hi)
    have h := sum_le_sum (D.cover rk hg bc i hi)
    rw [sum_const, Nat.nsmul_eq_mul, mul_comm, sum_add_distrib, sum_const, Nat.nsmul_eq_mul,
      mul_comm _ (1+2*k+_),add_mul] at h
    exact h.trans (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (D.Jsize hi)) _) variable')
  have h := sum_le_sum step
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,
    Nat.nsmul_eq_mul, mul_comm _ (n+_)] at h
  exact h.trans (Nat.add_le_add (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ fixed)) (le_refl _))

/-- Integer form of the numerical contradiction of §II.6. Here t and d
are both at least R/5, and w is large compared with k and n/R.
Keeping the two product bounds avoids division or rounding. -/
theorem numerical {n k t d w S : ℕ}
    (hk : 1 ≤ k) (ht : 100*k ≤ t) (hd : 100*k ≤ d)
    (hw : 100*(k+1) ≤ w) (hnt : 10*n ≤ w*t) (hnd : 10*n ≤ w*d)
    (low : t*d ≤ S + k*d + t*(3*k))
    (high : t*k < S → w*S ≤ (1+2*k)*S + (n+2*(w*k))*(d+1) + (n+w*k)*t) : False := by
  have pt : 0 < t := by omega
  have pd : 1 ≤ d := by omega
  have pw : 0 < w := by omega
  have near : 96*t*d ≤ 100*S := by
    nlinarith only [low, Nat.mul_le_mul_right d ht, Nat.mul_le_mul_left t hd]
  have many : t*k < S := by
    nlinarith only [near, Nat.mul_le_mul_left t hd, Nat.mul_pos pt hk]
  have left : 100*(n+2*(w*k)) ≤ 12*(w*t) := by
    nlinarith only [hnt, Nat.mul_le_mul_left w ht]
  have right : 100*(n+w*k) ≤ 11*(w*d) := by
    nlinarith only [hnd, Nat.mul_le_mul_left w hd]
  have loss : 50*(1+2*k) ≤ w := by omega
  nlinarith only [high many, Nat.mul_le_mul_right (d+1) left,
    Nat.mul_le_mul_right t right, Nat.mul_le_mul_left (w*t) pd,
    Nat.mul_le_mul_right S loss, Nat.mul_le_mul_left w near, Nat.mul_pos pw (Nat.mul_pos pt pd)]

/-- The hypotheses on the selected unmarked paths rule out this branch
configuration. No bound on the number of second transfers is needed here. -/
theorem contradiction (rk : M.eRank = n) (hg : Girth M n k)
    (hk : 1 ≤ k) (ht : 100*k ≤ F.I.card) (hd : 100*k ≤ (C \ F.B).card)
    (hw : 100*(k+1) ≤ D.X.card)
    (hnt : 10*n ≤ D.X.card * F.I.card) (hnd : 10*n ≤ D.X.card * (C \ F.B).card) :
    False :=
  numerical hk ht hd hw hnt hnd (D.lower rk hg) (D.upper rk hg)

end Branches
end RotaHighGirth.Growing
