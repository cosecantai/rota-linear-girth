/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Multigraph
public import BKLOT.Reserve
public import BKLOT.Partition71

/-!
# The excess multigraph (Proposition 10.3 of BKLOT, for triangles)

Let the vertex set of a tripartite graph be split into parts `P 0, …, P (k-1)`, with cells
`U^i_j = P i ∩ V_j`. For an edge set `H` and two parts `i₁, i₂`, let `p(i₁, i₂)` be the least number
of edges of `H` between `U^{i₁}_j` and `U^{i₂}_{j'}` over `j ≠ j'`. The *excess multigraph* `EM(H)`
on `K₃(k)` gives the pair `w^{i₁}_{j₁} w^{i₂}_{j₂}` the multiplicity
`e_H(U^{i₁}_{j₁}, U^{i₂}_{j₂}) - p(i₁, i₂)`. If `H` is `K₃`-divisible then so is `EM(H)`: the degree
of `w^{i₁}_{j₁}` into class `j` is the number of edges from `U^{i₁}_{j₁}` to `V_j` minus a sum not
depending on `j`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The number of edges of `H` between `A` and `B`, as ordered pairs. -/
def eAB (H : Finset (Sym2 W)) (A B : Finset W) : ℕ := #((A ×ˢ B).filter fun p => s(p.1, p.2) ∈ H)

theorem eAB_comm (H : Finset (Sym2 W)) (A B : Finset W) : eAB H A B = eAB H B A := by
  unfold eAB
  refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter, mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, by rw [Sym2.eq_swap]; exact hp.2⟩
  · rintro ⟨a, b⟩ _ ⟨a', b'⟩ _ h
    simp only [Prod.mk.injEq] at h
    rw [h.1, h.2]
  · rintro ⟨b, a⟩ hp
    simp only [mem_filter, mem_product] at hp
    exact ⟨(a, b), by simp only [mem_filter, mem_product]; exact ⟨⟨hp.1.2, hp.1.1⟩,
      by rw [Sym2.eq_swap]; exact hp.2⟩, rfl⟩

/-- The edges from `A` to `B` are the degrees of the vertices of `A` into `B`. -/
theorem eAB_eq_sum (H : Finset (Sym2 W)) (A B : Finset W) :
    eAB H A B = ∑ a ∈ A, dg H a B := by
  unfold eAB dg nbIn
  rw [card_filter, sum_product]
  refine sum_congr rfl fun a _ => ?_
  rw [card_filter]

variable (part : W → Fin 3) (P : ℕ → Finset W)

/-- The cell `U^i_j`. -/
def cell (v : KVert k) : Finset W := cls part (P v.1) v.2

/-- The least number of edges between two parts over pairs of distinct classes. -/
def pmin (H : Finset (Sym2 W)) (i₁ i₂ : ℕ) : ℕ :=
  ((univ : Finset (Fin 3 × Fin 3)).filter fun jj => jj.1 ≠ jj.2).inf' ⟨(0, 1), by simp⟩
    fun jj => eAB H (cls part (P i₁) jj.1) (cls part (P i₂) jj.2)

theorem pmin_le (H : Finset (Sym2 W)) (i₁ i₂ : ℕ) {j j' : Fin 3} (h : j ≠ j') :
    pmin part P H i₁ i₂ ≤ eAB H (cls part (P i₁) j) (cls part (P i₂) j') :=
  inf'_le (f := fun jj : Fin 3 × Fin 3 => eAB H (cls part (P i₁) jj.1) (cls part (P i₂) jj.2))
    (mem_filter.2 ⟨mem_univ (j, j'), h⟩)

theorem pmin_comm (H : Finset (Sym2 W)) (i₁ i₂ : ℕ) :
    pmin part P H i₁ i₂ = pmin part P H i₂ i₁ := by
  apply le_antisymm
  · refine le_inf' _ _ fun jj hjj => ?_
    rw [eAB_comm]
    exact pmin_le part P H i₁ i₂ (Ne.symm (mem_filter.1 hjj).2)
  · refine le_inf' _ _ fun jj hjj => ?_
    rw [eAB_comm]
    exact pmin_le part P H i₂ i₁ (Ne.symm (mem_filter.1 hjj).2)

/-- **The excess multigraph.** -/
def excess (k : ℕ) (H : Finset (Sym2 W)) : MG k := fun vu =>
  if vu.1.2 < vu.2.2 then
    eAB H (cell part P vu.1) (cell part P vu.2) - pmin part P H vu.1.1 vu.2.1
  else 0

theorem excess_val {k : ℕ} (H : Finset (Sym2 W)) {v u : KVert k} (h : v.2 ≠ u.2) :
    (excess part P k H).val v u =
      eAB H (cell part P v) (cell part P u) - pmin part P H v.1 u.1 := by
  unfold MG.val excess
  rcases lt_or_gt_of_ne h with hlt | hlt
  · simp only [if_pos hlt]
  · simp only [if_neg (not_lt.2 hlt.le), if_pos hlt]
    rw [eAB_comm, pmin_comm]

/-- **Proposition 10.3, divisibility.** If every vertex has the same degree into the two other
classes (that is, `H` is `K₃`-divisible), the excess multigraph is divisible. -/
theorem excess_divisible {k : ℕ} (H : Finset (Sym2 W))
    (hcover : ∀ j : Fin 3, cls part univ j = (range k).biUnion fun i => cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hdiv : ∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
      dg H v (cls part univ j) = dg H v (cls part univ j')) :
    (excess part P k H).Divisible := by
  intro v j j' hj hj'
  unfold MG.deg
  rw [Fintype.sum_congr _ _ fun i => excess_val part P H (u := (i, j)) (Ne.symm hj),
    Fintype.sum_congr _ _ fun i => excess_val part P H (u := (i, j')) (Ne.symm hj')]
  have hle : ∀ (j : Fin 3), j ≠ v.2 → ∀ i : Fin k,
      pmin part P H v.1 i ≤ eAB H (cell part P v) (cell part P (i, j)) :=
    fun j hj i => pmin_le part P H v.1 i (Ne.symm hj)
  rw [sum_tsub_distrib _ fun i _ => hle j hj i, sum_tsub_distrib _ fun i _ => hle j' hj' i]
  congr 1
  -- the sums over the parts are the edges into the whole class
  have hsum : ∀ j : Fin 3, ∑ i : Fin k, eAB H (cell part P v) (cell part P ((i, j) : KVert k)) =
      ∑ a ∈ cell part P v, dg H a (cls part univ j) := by
    intro j
    simp_rw [eAB_eq_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [hcover j]
    unfold dg
    rw [show nbIn H a ((range k).biUnion fun i => cls part (P i) j) =
      (range k).biUnion fun i => nbIn H a (cls part (P i) j) by
        ext z; simp only [mem_nbIn, mem_biUnion]; tauto]
    rw [card_biUnion]
    · rw [← Fin.sum_univ_eq_sum_range (fun i => #(nbIn H a (cls part (P i) j)))]
      rfl
    · intro i hi i' hi' hne
      exact (hdisjP i (mem_range.1 hi) i' (mem_range.1 hi') hne).mono
        ((nbIn_subset _ _ _).trans (cls_subset _ _ _))
        ((nbIn_subset _ _ _).trans (cls_subset _ _ _))
  rw [hsum j, hsum j']
  refine sum_congr rfl fun a ha => ?_
  have hpa : part a = v.2 := part_of_mem_cls ha
  exact hdiv a j j' (hpa ▸ hj) (hpa ▸ hj')

/-! ### The multiplicities are small -/

theorem eAB_le_of_dg {H : Finset (Sym2 W)} {A B B' : Finset W} {D c : ℕ} (hA : #A ≤ c)
    (h : ∀ a ∈ A, dg H a B ≤ dg H a B' + D) : eAB H A B ≤ eAB H A B' + D * c := by
  rw [eAB_eq_sum, eAB_eq_sum]
  calc ∑ a ∈ A, dg H a B ≤ ∑ a ∈ A, (dg H a B' + D) := sum_le_sum h
    _ = ∑ a ∈ A, dg H a B' + #A * D := by rw [sum_add_distrib, sum_const, smul_eq_mul]
    _ ≤ _ := Nat.add_le_add_left (by rw [Nat.mul_comm D c]; exact Nat.mul_le_mul_right D hA) _

/-- **(10.1) and (10.2).** If the cells have at most `c` vertices and the degrees of every vertex
into the two other classes of a part differ by at most `D`, every multiplicity of the excess
multigraph is at most `3Dc`. -/
theorem excess_le {k : ℕ} (H : Finset (Sym2 W)) {D c : ℕ}
    (hcell : ∀ v : KVert k, #(cell part P v) ≤ c)
    (hP2 : ∀ (i : Fin k) (v : W) (j j' : Fin 3), j ≠ part v → j' ≠ part v →
      dg H v (cls part (P i) j) ≤ dg H v (cls part (P i) j') + D)
    (e : KVert k × KVert k) : excess part P k H e ≤ 3 * (D * c) := by
  obtain ⟨v, u⟩ := e
  unfold excess
  split_ifs with h
  swap
  · exact Nat.zero_le _
  have hstep : ∀ (i₁ i₂ : Fin k) (x y y' : Fin 3), y ≠ x → y' ≠ x →
      eAB H (cls part (P i₁) x) (cls part (P i₂) y) ≤
        eAB H (cls part (P i₁) x) (cls part (P i₂) y') + D * c := by
    intro i₁ i₂ x y y' hy hy'
    refine eAB_le_of_dg (hcell (i₁, x)) fun a ha => ?_
    have hpa : part a = x := part_of_mem_cls ha
    exact hP2 i₂ a y y' (hpa ▸ hy) (hpa ▸ hy')
  obtain ⟨jj, hjj, hmin⟩ := exists_mem_eq_inf'
    (s := (univ : Finset (Fin 3 × Fin 3)).filter fun jj => jj.1 ≠ jj.2) ⟨(0, 1), by simp⟩
    (fun jj => eAB H (cls part (P v.1) jj.1) (cls part (P u.1) jj.2))
  have hjj' : jj.1 ≠ jj.2 := (mem_filter.1 hjj).2
  obtain ⟨z, hz1, hz2⟩ : ∃ z : Fin 3, z ≠ v.2 ∧ z ≠ jj.1 := by
    have : ∀ a b : Fin 3, ∃ z : Fin 3, z ≠ a ∧ z ≠ b := by decide
    exact this _ _
  have h1 := hstep v.1 u.1 v.2 u.2 z h.ne' hz1
  have h2 := hstep u.1 v.1 z v.2 jj.1 (Ne.symm hz1) (Ne.symm hz2)
  have h3 := hstep v.1 u.1 jj.1 z jj.2 hz2 (Ne.symm hjj')
  rw [eAB_comm H (cls part (P u.1) z), eAB_comm H (cls part (P u.1) z)] at h2
  have hp : pmin part P H v.1 u.1 = eAB H (cls part (P v.1) jj.1) (cls part (P u.1) jj.2) := hmin
  show eAB H (cls part (P v.1) v.2) (cls part (P u.1) u.2) - pmin part P H v.1 u.1 ≤ 3 * (D * c)
  rw [hp]
  generalize D * c = M at *
  omega

theorem MG.total_add {k : ℕ} (m m' : MG k) : (m + m').total = m.total + m'.total :=
  sum_add_distrib

theorem MG.length_le_total {k : ℕ} :
    ∀ {L : List (MG k)}, (∀ I ∈ L, I.Irreducible) → L.length ≤ L.sum.total
  | [], _ => Nat.zero_le _
  | I :: L, hL => by
    rw [List.length_cons, List.sum_cons, MG.total_add]
    have h1 := MG.total_pos (hL I List.mem_cons_self).1
    have h2 := MG.length_le_total fun I' hI' => hL I' (List.mem_cons_of_mem I hI')
    omega

/-- **Proposition 10.3.** If `H` is `K₃`-divisible, the cells have at most `c` vertices and the
degrees of every vertex into the two other classes of a part differ by at most `D`, then the excess
multigraph is a sum of at most `27 k² D c` irreducible divisible multigraphs. -/
theorem excess_decomp {k : ℕ} (H : Finset (Sym2 W)) {D c : ℕ}
    (hcover : ∀ j : Fin 3, cls part univ j = (range k).biUnion fun i => cls part (P i) j)
    (hdisjP : ∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (P i) (P i'))
    (hdiv : ∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
      dg H v (cls part univ j) = dg H v (cls part univ j'))
    (hcell : ∀ v : KVert k, #(cell part P v) ≤ c)
    (hP2 : ∀ (i : Fin k) (v : W) (j j' : Fin 3), j ≠ part v → j' ≠ part v →
      dg H v (cls part (P i) j) ≤ dg H v (cls part (P i) j') + D) :
    ∃ L : List (MG k), (∀ I ∈ L, I.Irreducible) ∧ L.sum = excess part P k H ∧
      L.length ≤ 9 * k ^ 2 * (3 * (D * c)) := by
  obtain ⟨L, hL, hsum⟩ := MG.exists_decomp _ (excess_divisible part P H hcover hdisjP hdiv)
  refine ⟨L, hL, hsum, (MG.length_le_total hL).trans ?_⟩
  rw [hsum]
  unfold MG.total
  calc ∑ e, excess part P k H e ≤ (univ : Finset (KVert k × KVert k)).card • (3 * (D * c)) :=
        sum_le_card_nsmul _ _ _ fun e _ => excess_le part P H hcell hP2 e
    _ = 9 * k ^ 2 * (3 * (D * c)) := by
        rw [smul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_fin]
        ring

end BKLOT
