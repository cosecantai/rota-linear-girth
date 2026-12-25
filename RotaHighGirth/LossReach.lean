module
public import RotaHighGirth.LossArena

/-! All arrivals in one row at one target share a closure. More than k
arrivals force reachability at almost every free position. -/

@[expose] public section
noncomputable section
namespace RotaHighGirth.Growing.Loss
open Finset Matroid
open scoped Classical
variable {E : Type*} [DecidableEq E] {n k : ℕ} {M : Matroid E}
  {B P : Fin n → Finset E} {t : ℝ} {j : Fin n} {H : Set E}
variable {b L : ℕ} {U : Finset E}
  {A C F Y R : Fin n → Finset E} {row : E → Fin n}
  {x y : E} {S : Finset (Fin n)}

def incoming (row : E → Fin n) (Y : Fin n → Finset E) (j : Fin n) (y : E) :=
  (Y j).filter fun x => row x = row y

def opens (M : Matroid E) (C F Y : Fin n → Finset E) (row : E → Fin n) (j : Fin n) (y : E) :=
  (F j).filter fun z => z ≠ y ∧
    ∃ x ∈ incoming row Y j y, removable M (replaced (C j) x y) z

def reachable (M : Matroid E) (C F Y : Fin n → Finset E) (row : E → Fin n) (j : Fin n) :=
  (F j).biUnion fun y => opens M C F Y row j y

structure Arrivals (M : Matroid E) (U : Finset E) (A C F Y : Fin n → Finset E)
    (row : E → Fin n) (b : ℕ) : Prop where
  loc : ∀ j, ∀ x ∈ Y j, x ∈ A (row x) ∧ x ∈ U ∧ x ∉ C j ∧ j ∈ mates F row x
  drop : ∀ j, ∀ y ∈ F j, ∀ x ∈ incoming row Y j y, loses M (C j) x y
  clear : ∀ j, ∀ y ∈ F j, (incoming row Y j y).Nonempty →
    4000*b ≤ (misses (A (row y)) (M.closure ((C j).erase y))).card

theorem reachSub (M : Matroid E) (C F Y : Fin n → Finset E) (row : E → Fin n) (j) :
    reachable M C F Y row j ⊆ F j :=
  biUnion_subset.mpr fun _ _ => filter_subset _ _

theorem Arrivals.sum (h : Arena M U k A C F row) (r : Arrivals M U A C F Y row b) (j) :
    ∑ y ∈ F j, (incoming row Y j y).card = (Y j).card := by
  unfold incoming
  rw [countEdges (F j) (Y j) (fun y x => row x = row y)]
  calc
    _ = ∑ _x ∈ Y j, 1 := by
      apply sum_congr rfl
      intro x hx
      obtain ⟨y,hy,eq⟩ := memMates.mp (r.loc j x hx).2.2.2
      apply le_antisymm
      · apply card_le_one.mpr
        intro u hu v hv
        exact h.unique j (mem_filter.mp hu).1 (mem_filter.mp hv).1
          ((mem_filter.mp hu).2.symm.trans (mem_filter.mp hv).2)
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,eq.symm⟩⟩
    _ = _ := by simp

theorem Arrivals.target (r : Arrivals M U A C F Y row b) (j y) :
    incoming row Y j y ⊆ A (row y) := by
  intro x hx
  rw [← (mem_filter.mp hx).2]
  exact (r.loc j x (mem_filter.mp hx).1).1

theorem Arrivals.serves (h : Arena M U k A C F row) (r : Arrivals M U A C F Y row b)
    (hy : y ∈ F j) (hx : x ∈ incoming row Y j y) :
    Serves M (C j) (C j \ F j) (opens M C F Y row j y) x y := by
  refine ⟨h.free j hy,r.drop j y hy x hx,?_⟩
  intro z hz can
  obtain ⟨inC,no⟩ := mem_sdiff.mp hz
  obtain ⟨ne,mem⟩ := mem_erase.mp inC
  exact mem_filter.mpr ⟨by_contra fun absent => no (mem_sdiff.mpr ⟨mem,absent⟩),ne,x,hx,can⟩

theorem Arrivals.any (h : Arena M U k A C F row) (r : Arrivals M U A C F Y row b)
    (hx : x ∈ Y j) :
    ∃ y, Serves M (C j) (C j \ F j) (reachable M C F Y row j) x y := by
  obtain ⟨y,hy,e⟩ := memMates.mp (r.loc j x hx).2.2.2
  have u := r.serves h hy (show x ∈ incoming row Y j y from mem_filter.mpr ⟨hx,e.symm⟩)
  exact ⟨y,u.1,u.2.1,fun z hz ok => mem_biUnion.mpr ⟨y,hy,u.2.2 z hz ok⟩⟩

theorem Arrivals.broad (h : Arena M U k A C F row) (r : Arrivals M U A C F Y row b)
    (many : k < (Y j).card) : n ≤ (reachable M C F Y row j).card + 4*k := by
  exact h.law.broad (h.sub j) (h.fixed j) sdiff_subset
    ((reachSub ..).trans (h.free j)) (fun x hx => (r.loc j x hx).2.1)
    (disjoint_left.mpr fun x hx hy => (r.loc j x hy).2.2.1 hx)
    many (fun x hx => r.any h hx)

theorem Arrivals.wide (h : Arena M U k A C F row) (r : Arrivals M U A C F Y row b)
    (hy : y ∈ F j) (many : k < (incoming row Y j y).card) :
    n ≤ (opens M C F Y row j y).card + 4*k := by
  exact h.law.broad (h.sub j) (h.fixed j) sdiff_subset
    ((filter_subset _ _).trans (h.free j)) (fun x hx => (r.loc j x (mem_filter.mp hx).1).2.1)
    (disjoint_left.mpr fun x hx g => (r.loc j x (mem_filter.mp g).1).2.2.1 hx)
    many (fun x hx => ⟨y,r.serves h hy hx⟩)

def potential (A F : Fin n → Finset E) (row : E → Fin n) (j : Fin n) :=
  ∑ x ∈ F j, (A (row x)).card

theorem Arrivals.upper (h : Arena M U k A C F row) (r : Arrivals M U A C F Y row b)
    (q : Scale n k b L) (j : Fin n) (many : ∀ i, 98*n ≤ 100*(A i).card) :
    (Y j).card + 1000*b*n ≤ potential A F row j := by
  have one (y) (hy : y ∈ F j) : (incoming row Y j y).card + 4000*b ≤ (A (row y)).card := by
    by_cases e : (incoming row Y j y).Nonempty
    · let Z := misses (A (row y)) (M.closure ((C j).erase y))
      have inc : incoming row Y j y ⊆ A (row y) \ Z := by
        intro x hx
        exact mem_sdiff.mpr ⟨r.target j y hx,fun out => (mem_filter.mp out).2
          ((r.drop j y hy x hx).inside (h.free j hy)
            (h.law.ground (r.loc j x (mem_filter.mp hx).1).2.1))⟩
      have eq := card_sdiff_add_card_eq_card (show Z ⊆ A (row y) from filter_subset _ _)
      have z : 4000*b ≤ Z.card := r.clear j y hy e
      have := card_le_card inc
      omega
    rw [not_nonempty_iff_eq_empty.mp e,card_empty]
    have := q.small
    have := many (row y)
    omega
  have le := sum_le_sum one
  rw [sum_add_distrib,r.sum h,sum_const,smul_eq_mul] at le
  have half : n ≤ 2*(F j).card := by have := h.many j; have := q.width; omega
  have big : 1000*b*n ≤ (F j).card*(4000*b) := by
    linarith [Nat.mul_le_mul_left b half, Nat.zero_le (b*n)]
  exact le_trans (Nat.add_le_add_left big _) le

end RotaHighGirth.Growing.Loss
