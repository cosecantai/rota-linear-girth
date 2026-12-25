module

public import RotaHighGirth.Geometry

@[expose] public section
namespace RotaHighGirth
open Finset Matroid
open scoped Classical

variable {E : Type*} [DecidableEq E] {M : Matroid E} {n : ℕ}

/-- The ordered pair of columns and a family of active paths in §3.
Index each path by its outgoing label. -/
structure Active (M : Matroid E) (n : ℕ) where
  A : Finset E
  B : Finset E
  I : Finset E
  b : E → E
  P : E → Finset (Fin n)
  size : A.card = n
  ground : (A : Set E) ⊆ M.E
  base : M.IsBase B
  src : I ⊆ A \ B
  dst : ∀ i ∈ I, b i ∈ B \ A
  inj : Set.InjOn b I
  disj : (I : Set E).PairwiseDisjoint P
  delete : ∀ i ∈ I, M.Indep (A.erase i)
  out : ∀ i ∈ I, b i ∉ M.closure A
  transfer : ∀ i ∈ I, i ∈ M.closure (B.erase (b i))

namespace Active
variable (F : Active M n)

/-- Indices omitted at both ends. -/
def missing (C : Finset E) := F.I.filter fun i => i ∉ C ∧ F.b i ∉ C

def moved (i : E) := insert i (F.B.erase (F.b i))

def K (i x : E) := M.closure ((insert (F.b i) (F.A.erase x) : Finset E).erase i)

theorem repair (rk : M.eRank = n) {i x : E} (hi : i ∈ F.I) (hx : x ∈ F.I) :
    M.IsBase (insert (F.b i) (F.A.erase x) : Finset E) := by
  have hb := mem_sdiff.mp (F.dst i hi)
  have hne : F.b i ∉ F.A.erase x := fun h => hb.2 (mem_erase.mp h).2
  have hm := (mem_sdiff.mp (F.src hx)).1
  apply baseOfSize rk
  · rw [card_insert_of_notMem hne,card_erase_of_mem hm]
    have := card_pos.mpr (show F.A.Nonempty from ⟨_,hm⟩)
    have := F.size
    omega
  · rw [coe_insert, (F.delete x hx).insert_indep_iff_of_notMem hne]
    exact ⟨F.base.subset_ground hb.1,fun h => F.out i hi
      (M.closure_subset_closure (coe_subset.mpr (erase_subset _ _)) h)⟩

theorem movedDep {i : E} (hi : i ∈ F.I) : M.Dep (F.moved i) := by
  have ne := (mem_sdiff.mp (F.src hi)).2
  have sub : (↑(F.B.erase (F.b i)) : Set E) ⊆ ↑F.B := coe_subset.mpr (erase_subset _ _)
  rw [moved,coe_insert,(F.base.indep.subset sub).insert_dep_iff]
  exact ⟨F.transfer i hi,fun h => ne (sub h)⟩

theorem movedSize (rk : M.eRank = n) {i : E} (hi : i ∈ F.I) : (F.moved i).card = n := by
  have hb := (mem_sdiff.mp (F.dst i hi)).1
  have ne := (mem_sdiff.mp (F.src hi)).2
  rw [moved,card_insert_of_notMem (show i ∉ F.B.erase (F.b i) by simp [ne]),
    card_erase_of_mem hb]
  have := card_pos.mpr (show F.B.Nonempty from ⟨_,hb⟩)
  have := baseSize rk F.base
  omega

/-- An off-diagonal test can fail at only one index. The diagonal
has already used one of the two exceptions. -/
theorem offDiagonal (rk : M.eRank = n) (hg : HighGirth M n) {x : E}
    (hx : x ∈ F.I) :
    (F.I.filter fun i => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))).card ≤ 1 := by
  let S := F.I.filter fun i => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))
  have sub : insert x S ⊆ F.I := insert_subset hx (filter_subset _ _)
  have hx' := mem_sdiff.mp (F.src hx)
  have small := twoExceptions rk hg F.base (F.ground hx'.1) hx'.2 (insert x S)
    F.b (F.inj.mono (coe_subset.mpr sub))
    (fun i hi => (mem_sdiff.mp (F.dst i (sub hi))).1)
    (by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact F.transfer _ hx
      · exact (mem_filter.mp hi).2.2)
  rw [card_insert_of_notMem (show x ∉ S by simp [S])] at small
  change S.card ≤ 1
  omega

/-- Select the switch for the reversal in Lemma 3.4 by averaging. -/
theorem reverseIndex (rk : M.eRank = n) (hg : HighGirth M n) (ne : F.I.Nonempty) :
    ∃ i ∈ F.I, (F.I.filter fun x => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))).card ≤ 1 := by
  apply exists_le_of_sum_le ne
  rw [countEdges]
  exact sum_le_sum fun _ h => F.offDiagonal rk hg h

end Active

/-- All the second transfers used in Lemma 3.3. J i indexes Q by its endpoint
in C. The last two conditions describe the extra reverse switches that local
minimality must block. No numerical loss or survivor estimates are assumed. -/
structure Branches (F : Active M n) (C : Finset E) where
  J : E → Finset E
  R : E → Finset (Fin n)
  Q : E → E → Finset (Fin n)
  y : E → E
  z : E → E → E
  groundC : (C : Set E) ⊆ M.E
  sizeC : C.card = n
  rdisj : (F.missing C : Set E).PairwiseDisjoint R
  qdisj : ∀ i ∈ F.I, (J i : Set E).PairwiseDisjoint (Q i)
  diag : ∀ x ∈ F.missing C, ¬Disjoint (F.P x) (R x)
  ydst : ∀ x ∈ F.missing C, y x ∈ C \ F.A
  yinj : Set.InjOn y (F.missing C)
  jdst : ∀ i ∈ F.I, J i ⊆ C \ F.moved i
  jsrc : ∀ i ∈ F.I, ∀ c ∈ J i, z i c ∈ F.moved i \ C
  active : ∀ i ∈ F.I,
    (C.filter fun c => c ∉ M.closure (F.B.erase (F.b i))).card ≤ (J i).card + 1
  bad : M.Dep C → ∀ i ∈ F.I, ∀ c ∈ J i, Essential M C c
  second : M.IsBase C → ∀ i ∈ F.I, ∀ c ∈ J i, z i c ∈ M.closure (C.erase c)
  blockP : ∀ i ∈ F.I, ∀ x ∈ F.I, i ≠ x →
    x ∉ M.closure (F.B.erase (F.b i)) → ¬Essential M (F.moved i) (F.b x) → F.b x ∈ F.K i x
  blockR : M.IsBase C → ∀ i ∈ F.I, ∀ c ∈ J i, ∀ x ∈ F.missing C,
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
variable {F : Active M n} {C : Finset E} (D : Branches F C)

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

/-- The lower bound for the total number of second transfers, Equation (3). -/
theorem lower (rk : M.eRank = n) (hg : HighGirth M n) :
    F.I.card * (C \ F.B).card ≤ D.total + 2 * (C \ F.B).card + F.I.card := by
  let P (i c : E) := c ∈ M.closure (F.B.erase (F.b i))
  have low (i : E) (hi : i ∈ F.I) :
      (C \ F.B).card ≤ (D.J i).card + 1 + ((C \ F.B).filter (P i)).card := by
    have h := card_filter_add_card_filter_not (s := C \ F.B) (P i)
    have le : ((C \ F.B).filter fun c => ¬ P i c).card ≤ (D.J i).card + 1 :=
      (card_le_card (filter_subset_filter _ sdiff_subset)).trans (D.active i hi)
    omega
  have high (c : E) (hc : c ∈ C \ F.B) : (F.I.filter fun i => P i c).card ≤ 2 := by
    obtain ⟨hcC,out⟩ := mem_sdiff.mp hc
    exact twoExceptions rk hg F.base (D.groundC hcC) out _ F.b
      (F.inj.mono (coe_subset.mpr (filter_subset _ _)))
      (fun i hi => (mem_sdiff.mp (F.dst i (mem_filter.mp hi).1)).1)
      (fun _ hi => (mem_filter.mp hi).2)
  have h := sum_le_sum low
  rw [sum_add_distrib, sum_add_distrib, countEdges, sum_const, sum_const,
    Nat.nsmul_eq_mul, Nat.nsmul_eq_mul, mul_one] at h
  have h' := sum_le_sum high
  rw [sum_const, Nat.nsmul_eq_mul, mul_comm _ 2] at h'
  unfold total
  omega

theorem thirdBase (rk : M.eRank = n) (hg : HighGirth M n)
    (many : F.I.card < D.total) : M.IsBase C := by
  apply baseOfSize rk D.sizeC
  by_contra bad
  have dep := (not_indep_iff D.groundC).mp bad
  have low (i : E) (hi : i ∈ F.I) : (D.J i).card ≤ 1 := by
    have := essentialBound hg dep (D.J i) id ((Set.injOn_id _)) (D.bad dep i hi)
    have := D.sizeC
    omega
  have le := sum_le_sum low
  simp only [sum_const,Nat.nsmul_eq_mul,mul_one] at le
  exact many.not_ge le

private theorem firstFlat (rk : M.eRank = n) (hg : HighGirth M n) (F : Active M n)
    (C : Finset E) :
    (∑ i ∈ F.I, ((F.missing C).filter fun x => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))).card)
      ≤ (F.missing C).card := by
  rw [countEdges]
  simpa using sum_le_sum (s := F.missing C) (fun x hx =>
    F.offDiagonal rk hg (mem_filter.mp hx).1)

private theorem survivors (rk : M.eRank = n) (hg : HighGirth M n) :
    (∑ i ∈ F.I, ((F.missing C).filter fun x =>
      i ≠ x ∧ F.b x ∈ F.K i x ∧ D.y x ∈ F.K i x).card) ≤ 2*(F.missing C).card := by
  rw [countEdges,mul_comm]
  suffices le : ∀ x ∈ F.missing C, (F.I.filter fun i =>
      i ≠ x ∧ F.b x ∈ F.K i x ∧ D.y x ∈ F.K i x).card ≤ 2 by
    simpa using sum_le_sum le
  intro x hx
  obtain ⟨hxI,-,hxmiss⟩ := mem_filter.mp hx
  have hb := mem_sdiff.mp (F.dst x hxI)
  have hy := mem_sdiff.mp (D.ydst x hx)
  have ne : F.b x ≠ D.y x := fun h => hxmiss (h.symm ▸ hy.1)
  apply twoIntersections rk hg F.ground F.size (mem_sdiff.mp (F.src hxI)).1
    (F.base.subset_ground hb.1) (D.groundC hy.1) hb.2 hy.2 ne _ id F.b (Set.injOn_id _)
  · intro i hi
    exact mem_erase.mpr ⟨(mem_filter.mp hi).2.1,
      (mem_sdiff.mp (F.src (mem_filter.mp hi).1)).1⟩
  · exact fun _ hi => F.repair rk (mem_filter.mp hi).1 hxI
  · intro i hi
    have h := (mem_filter.mp hi).2.2
    exact Set.insert_subset h.1 (Set.singleton_subset_iff.mpr h.2)

private theorem secondFlat (rk : M.eRank = n) (hg : HighGirth M n)
    (bc : M.IsBase C) (i : E) (hi : i ∈ F.I) :
    (∑ c ∈ D.J i, ((F.missing C).filter fun x => x ∈ M.closure (C.erase c)).card)
      ≤ 2*(F.missing C).card := by
  rw [countEdges,mul_comm]
  suffices le : ∀ x ∈ F.missing C, ((D.J i).filter fun c => x ∈ M.closure (C.erase c)).card ≤ 2 by
    simpa using sum_le_sum le
  intro x hx
  obtain ⟨hxI,hxc,-⟩ := mem_filter.mp hx
  exact twoExceptions rk hg bc (F.ground (mem_sdiff.mp (F.src hxI)).1)
    hxc _ id (Set.injOn_id _) (fun _ h => (mem_sdiff.mp (D.jdst i hi (mem_filter.mp h).1)).1)
    (fun _ h => (mem_filter.mp h).2)

private theorem bad2 (bc : M.IsBase C) (i : E) (hi : i ∈ F.I)
    (c : E) (hc : c ∈ D.J i) : M.Dep (insert (D.z i c) (C.erase c) : Finset E) := by
  have ne := (mem_sdiff.mp (D.jsrc i hi c hc)).2
  have sub : (↑(C.erase c) : Set E) ⊆ ↑C := coe_subset.mpr (erase_subset _ _)
  rw [coe_insert,(bc.indep.subset sub).insert_dep_iff]
  exact ⟨D.second bc i hi c hc,fun h => ne (sub h)⟩

private noncomputable def fixedLoss (i : E) :=
  ((F.missing C).filter fun x => ¬Disjoint (F.P i) (D.R x)).card +
  ((F.missing C).filter fun x => i ≠ x ∧ x ∈ M.closure (F.B.erase (F.b i))).card +
  ((F.missing C).filter fun x => i ≠ x ∧ F.b x ∈ F.K i x ∧ D.y x ∈ F.K i x).card

private noncomputable def variableLoss (i c : E) :=
  ((F.missing C).filter fun x => ¬Disjoint (D.Q i c) (D.R x)).card +
  ((F.missing C).filter fun x => x ∈ M.closure (C.erase c)).card

private theorem cover (rk : M.eRank = n) (hg : HighGirth M n)
    (bc : M.IsBase C) (i : E) (hi : i ∈ F.I) (c : E) (hc : c ∈ D.J i) :
    (F.missing C).card ≤ 3 + D.fixedLoss i + D.variableLoss i c := by
  let X := F.missing C
  let Z := insert (D.z i c) (C.erase c)
  let Y := X.filter fun x => D.y x = F.b i
  let L := X.filter fun x => Essential M (F.moved i) (F.b x)
  let T := X.filter fun x => Essential M Z (D.y x)
  have yc : Y.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    exact D.yinj (mem_filter.mp ha).1 (mem_filter.mp hb).1
      ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm)
  have lc : L.card ≤ 1 := by
    have sub : L ⊆ F.I := (filter_subset _ _).trans (filter_subset _ _)
    have := essentialBound hg (F.movedDep hi) L F.b
      (F.inj.mono (coe_subset.mpr sub)) (fun _ h => (mem_filter.mp h).2)
    have := F.movedSize rk hi
    omega
  have tc : T.card ≤ 1 := by
    have hzc := (mem_sdiff.mp (D.jsrc i hi c hc)).2
    have hcc := (mem_sdiff.mp (D.jdst i hi hc)).1
    have hz : Z.card ≤ n := by
      rw [show Z = _ from rfl,card_insert_of_notMem (show D.z i c ∉ C.erase c by simp [hzc]),
        card_erase_of_mem hcc]
      have := D.sizeC
      have := card_pos.mpr (show C.Nonempty from ⟨c,hcc⟩)
      omega
    have := essentialBound hg (D.bad2 bc i hi c hc) T D.y
      (D.yinj.mono (coe_subset.mpr (filter_subset _ _))) (fun _ h => (mem_filter.mp h).2)
    dsimp [Z] at hz
    omega
  refine le_trans ?_ (Nat.add_le_add_right
    (Nat.add_le_add_right (show Y.card + L.card + T.card ≤ 3 by omega) _) _)
  unfold Y L T X fixedLoss variableLoss
  simp only [card_filter, ← sum_add_distrib]
  rw [← sum_const_nat (f := fun _ : E => (1 : ℕ)) (s := F.missing C)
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
  have bp := D.blockP i hi x (mem_filter.mp hx).1 ne ef el
  have br := D.blockR bc i hi c hc x hx ep eq ey eg et
  rw [ite_eq_left (And.intro ne (And.intro bp br))]
  omega

/-- Lemma 3.3. The seven loss bounds and the survivor bound are consequences,
not assumptions. This form retains S for later arithmetic. -/
theorem upper (rk : M.eRank = n) (hg : HighGirth M n)
    (many : F.I.card < D.total) :
    (F.missing C).card * D.total ≤ 3*D.total +
      (n+3*(F.missing C).card)*((C \ F.B).card+1) +
      (n+2*(F.missing C).card)*F.I.card := by
  let k := (F.missing C).card
  let d := (C \ F.B).card
  have bc := D.thirdBase rk hg many
  have fixed : (∑ i ∈ F.I, D.fixedLoss i) ≤ n + 3*k := by
    simp only [fixedLoss,sum_add_distrib]
    dsimp [k]
    exact (Nat.add_le_add (Nat.add_le_add (meetings F.disj D.rdisj) (firstFlat rk hg F C)) (D.survivors rk hg)).trans (by omega)
  have step (i : E) (hi : i ∈ F.I) :
      k * (D.J i).card ≤ 3 * (D.J i).card + D.fixedLoss i * (d+1) + (n+2*k) := by
    have variable' : (∑ c ∈ D.J i, D.variableLoss i c) ≤ n+2*k := by
      simp only [variableLoss,sum_add_distrib]
      exact Nat.add_le_add (meetings (D.qdisj i hi) D.rdisj) (D.secondFlat rk hg bc i hi)
    have h := sum_le_sum (D.cover rk hg bc i hi)
    rw [sum_const, Nat.nsmul_eq_mul, mul_comm, sum_add_distrib, sum_const, Nat.nsmul_eq_mul,
      mul_comm _ (3+_),add_mul] at h
    exact h.trans (Nat.add_le_add (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (D.Jsize hi)) _) variable')
  have h := sum_le_sum step
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← sum_mul,sum_const,
    Nat.nsmul_eq_mul, mul_comm _ (n+_)] at h
  exact h.trans (Nat.add_le_add (Nat.add_le_add (le_refl _) (Nat.mul_le_mul_right _ fixed)) (le_refl _))
end Branches
end RotaHighGirth
