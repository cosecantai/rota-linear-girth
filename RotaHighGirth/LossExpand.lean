module
public import RotaHighGirth.LossCrowd

/-! The first two rounds, subsequent multiplicative growth and the dense-target contradiction. -/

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

def pool (M : Matroid E) (C F Y : Fin n → Finset E) (row : E → Fin n) :=
  univ.biUnion (reachable M C F Y row)

theorem poolSize (h : Arena M U k A C F row) (Y : Fin n → Finset E)
    (S : Finset (Fin n)) (d : ℕ)
    (wide : ∀ j ∈ S, n ≤ (reachable M C F Y row j).card*d) :
    S.card*n ≤ (pool M C F Y row).card*d := by
  have le := sum_le_sum wide
  rw [sum_const,smul_eq_mul,← sum_mul] at le
  apply le.trans
  apply Nat.mul_le_mul_right
  rw [← card_biUnion (fun i _ j _ ne =>
    (h.sepFree i j ne).mono (reachSub M C F Y row i) (reachSub M C F Y row j))]
  exact card_le_card <| biUnion_subset_biUnion_of_subset_left (reachable M C F Y row) (subset_univ S)

theorem Arrivals.init (h : Arena M U k A C F row) (q : Scale n k b L)
    (r : Arrivals M U A C F Y row b) (xu : x ∈ U)
    (seed : 1000*b ≤ (destinations Y x).card) :
    100*b*n ≤ (pool M C F Y row).card * (10*k) := by
  let W := univ.filter fun j => ∃ T ⊆ C j, T.card ≤ n/(3*(k+2)) ∧ x ∈ M.closure T
  have cap : W.card ≤ k+1 := h.shortExclusions x xu
  have le := card_sdiff_add_card_inter (destinations Y x) W
  have few := card_le_card (show (destinations Y x) ∩ W ⊆ W from inter_subset_right)
  have many : 100*b ≤ (destinations Y x \ W).card := by have := q.cost; have := q.pos; omega
  apply (Nat.mul_le_mul_right n many).trans
  apply poolSize h
  intro j hj
  obtain ⟨dest,good⟩ := mem_sdiff.mp hj
  have hx := (mem_filter.mp dest).2
  obtain ⟨y,serv⟩ := r.any h hx
  exact q.shortSize _ (h.law.first (h.sub j) (h.fixed j) sdiff_subset
    ((reachSub M C F Y row j).trans (h.free j)) xu (r.loc j x hx).2.2.1 serv
    (fun T ts sz inside => good (mem_filter.mpr ⟨mem_univ _,T,ts,sz,inside⟩)))

theorem noExpansion (h : Arena M U k A C F row) (q : Scale n k b L)
    (many : ∀ i, 98*n ≤ 100*(A i).card)
    (Z : ℕ → Fin n → Finset E)
    (arr : ∀ i ≤ L+3, Arrivals M U A C F (Z i) row b)
    (seed : ∃ x ∈ U, 1000*b ≤ (destinations (Z 0) x).card)
    (send : ∀ i ≤ L, ∀ x ∈ pool M C F (Z i) row,
      1000*b ≤ (destinations (Z (i+1)) x).card)
    (cover : ∀ i ≤ L+2, ∀ j ∈ hot (Z i) (4*k*n), lost F (Z (i+1)) row j ≤ 10*b*n) :
    False := by
  obtain ⟨x,xu,s⟩ := seed
  have init := q.second ((arr 0 (by omega)).init h q xu s) (send 0 (by omega))
  apply q.force (fun i => (hot (Z (i+1)) k).card) init
  · exact fun i => (card_le_univ _).trans_eq (Fintype.card_fin _)
  intro i hi wide
  have enough : (hot (Z (i+1)) k).card*n ≤ 2*(pool M C F (Z (i+1)) row).card := by
    rw [mul_comm 2]
    apply poolSize h
    intro j hj
    have := (arr (i+1) (by omega)).broad h (mem_filter.mp hj).2
    have := q.width
    omega
  apply q.step _ wide enough (send (i+1) (by omega))
  by_contra! big
  have dense := denseTargets h q _ big (cover (i+1+1) (by omega))
  -- The strong targets occur at i+2. Two later rounds finish.
  exact noDense h q many (arr (i+3+1) (by omega)) dense (cover (i+3) (by omega))
end RotaHighGirth.Growing.Loss
