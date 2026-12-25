/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma74
public import BKLOT.PartSeqChild

/-!
# Corollary 7.5 of BKLOT for tripartite graphs

Let `G` be a `K₃`-divisible tripartite graph with `n` vertices in each class in which every vertex
has at least `(3/4 + ε) n` neighbours in each other class, with a partition sequence as in
`BKLOT.exists_partSeq_full` (density error `α/2`) and reserve graphs `R_p` as in
`BKLOT.exists_reserve_seq` (error `γ`). If `12kγ ≤ α ≤ min(ε, ρ/128)`, `ρ ≤ 1/32` and the classes of
all parts have at least `128/α` vertices, then for every part `S` of level `q - 1`, all children
`U, U'` of `S` and all `x, y ∈ S`, writing `u = |U_j|`:

* (i) `d_{R_q}(x, U_j) ≤ ρ d_{G_q}(x, U_j) + α u`;
* (ii) `d_{R_q}({x, y}, U_j) ≤ (ρ² + α) u`;
* (iii) `|d_{R_q}(x, U_j) - d_{R_q}(x, U'_{j'})| ≤ 3 α u` if `x ∉ U ∪ U'` and `x ∉ V_j ∪ V_{j'}`;
* (iv) `d_{G'}(y, N_{R_q}(x, U_j)) ≥ ρ d_{G_q}(x, U_j)/2 + ρ u/64` if `x ∉ U`, `y ∈ U` and
  `x, y ∉ V_j`, where `G' = G_{q+1} - R_{q+1}` (`G' = G` at the last level).

In (iv) the paper's `ρ^{5/4} u` is replaced by `ρ u/64`, which is larger when `ρ ≤ 32^{-4}`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem dg_edgeFinset (G : SimpleGraph W) [DecidableRel G.Adj] (x : W) (T : Finset W) :
    dg G.edgeFinset x T = #(T.filter (G.Adj x)) := by
  unfold dg nbIn
  congr 1
  ext z
  simp

theorem nbIn_crossE_outside {Pt : ℕ → ℕ → Finset W} {k q t : ℕ} (E : Finset (Sym2 W))
    (hdisj : ∀ i < k ^ q, ∀ i' < k ^ q, i ≠ i' → Disjoint (Pt q i) (Pt q i')) (ht : t < k ^ q)
    {x : W} (hx : x ∉ Pt q t) {T : Finset W} (hT : T ⊆ Pt q t) :
    nbIn (crossE Pt k q E) x T = nbIn E x T := by
  ext z
  simp only [mem_nbIn, crossE, mem_filter]
  constructor
  · rintro ⟨hz, h, -⟩; exact ⟨hz, h⟩
  · rintro ⟨hz, h⟩
    refine ⟨hz, h, fun i' hi' hall => ?_⟩
    have hx' := hall x (Sym2.mem_mk_left _ _)
    have hz' := hall z (Sym2.mem_mk_right _ _)
    by_cases hit : i' = t
    · subst hit; exact hx hx'
    · exact disjoint_left.1 (hdisj i' hi' t ht hit) hz' (hT hz)

theorem dg_le_crossE {Pt : ℕ → ℕ → Finset W} {k q t : ℕ} (E : Finset (Sym2 W))
    (hdisj : ∀ i < k ^ q, ∀ i' < k ^ q, i ≠ i' → Disjoint (Pt q i) (Pt q i')) (ht : t < k ^ q)
    {y : W} (hy : y ∈ Pt q t) (T : Finset W) :
    dg E y T ≤ dg (crossE Pt k q E) y T + #(T ∩ Pt q t) := by
  unfold dg
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro z hz
  obtain ⟨hzT, he⟩ := mem_nbIn.1 hz
  by_cases hc : s(y, z) ∈ crossE Pt k q E
  · exact mem_union_left _ (mem_nbIn.2 ⟨hzT, hc⟩)
  · refine mem_union_right _ (mem_inter.2 ⟨hzT, ?_⟩)
    obtain ⟨i', hi', hall⟩ : ∃ i' < k ^ q, ∀ v ∈ s(y, z), v ∈ Pt q i' := by
      by_contra hn
      exact hc (mem_filter.2 ⟨he, fun i' hi' hall => hn ⟨i', hi', hall⟩⟩)
    have hy' := hall y (Sym2.mem_mk_left _ _)
    by_cases hit : i' = t
    · subst hit; exact hall z (Sym2.mem_mk_right _ _)
    · exact absurd hy (disjoint_left.1 (hdisj i' hi' t ht hit) hy')

theorem dg_sdiff_add {A B : Finset (Sym2 W)} (hBA : B ⊆ A) (y : W) (T : Finset W) :
    dg (A \ B) y T + dg B y T = dg A y T := by
  unfold dg
  have h1 : nbIn (A \ B) y T = nbIn A y T \ nbIn B y T := by
    ext z; simp only [mem_nbIn, mem_sdiff]; tauto
  have h2 : nbIn B y T ⊆ nbIn A y T := fun z hz =>
    mem_nbIn.2 ⟨(mem_nbIn.1 hz).1, hBA (mem_nbIn.1 hz).2⟩
  rw [h1, card_sdiff_add_card_eq_card h2]

theorem card_inter_ge {U A B : Finset W} (hA : A ⊆ U) (hB : B ⊆ U) :
    #A + #B ≤ #(A ∩ B) + #U := by
  have := card_union_add_card_inter A B
  have := card_le_card (union_subset hA hB)
  omega

section Cor75

variable (part : W → Fin 3) (G : SimpleGraph W) [DecidableRel G.Adj] {n k ℓ : ℕ}
  {α ε ρ γ : ℝ} (Pt : ℕ → ℕ → Finset W) (R : ℕ → Finset (Sym2 W))

/-- The hypotheses of Corollary 7.5. -/
structure Cor75Hyp : Prop where
  hk : 16 ≤ k
  hα : 0 < α
  hα1 : α ≤ 1
  hαε : α ≤ ε
  hαρ : α ≤ ρ / 128
  hρ0 : 0 < ρ
  hρ : ρ ≤ 1 / 32
  hγ0 : 0 ≤ γ
  hγ : 12 * k * γ ≤ α
  hn : ∀ j, #(cls part univ j) = n
  hn0 : 0 < n
  hdiv : ∀ v, ∀ j j', j ≠ part v → j' ≠ part v →
    #((cls part univ j).filter (G.Adj v)) = #((cls part univ j').filter (G.Adj v))
  hdeg : ∀ v, ∀ j, j ≠ part v → (3 / 4 + ε) * n ≤ #((cls part univ j).filter (G.Adj v))
  hsize : ∀ q ≤ ℓ, ∀ i < k ^ q, ∃ N : ℕ, (∀ j, #(cls part (Pt q i) j) = N) ∧ 2 * k ≤ N ∧
    128 / α ≤ N
  hlev : ∀ q ≤ ℓ, (∀ i < k ^ q, ∀ i' < k ^ q, i ≠ i' → Disjoint (Pt q i) (Pt q i')) ∧
    ∀ v, ∃ i < k ^ q, v ∈ Pt q i
  hsub : ∀ q < ℓ, ∀ i < k ^ q, ∀ r < k, Pt (q + 1) (k * i + r) ⊆ Pt q i
  hsz : ∀ q < ℓ, ∀ i < k ^ q, ∀ N, (∀ j, #(cls part (Pt q i) j) = N) →
    ∀ r < k, ∀ j, #(cls part (Pt (q + 1) (k * i + r)) j) = (eqSizes N k).getD r 0
  hchild : ∀ q < ℓ, ∀ i < k ^ q, ∀ r < k, ∀ v ∈ Pt q i, ∀ j,
    |rd G v (cls part (Pt (q + 1) (k * i + r)) j) - rd G v (cls part univ j)| ≤ α / 2
  hin : ∀ q ≤ ℓ, ∀ i < k ^ q, ∀ v ∈ Pt q i, ∀ j,
    |rd G v (cls part (Pt q i) j) - rd G v (cls part univ j)| ≤ α / 2
  hR : ∀ p, 1 ≤ p → p ≤ ℓ → LevelOK part G.edgeFinset Pt k ℓ ρ γ (R p) (R (p - 1)) p

variable {part G Pt R}

theorem Cor75Hyp.child_lt (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {q i r : ℕ} (hi : i < k ^ q) (hr : r < k) : k * i + r < k ^ (q + 1) := by
  calc k * i + r < k * i + k := by omega
    _ = k * (i + 1) := by ring
    _ ≤ k * k ^ q := Nat.mul_le_mul_left _ hi
    _ = k ^ (q + 1) := by rw [pow_succ, mul_comm]

/-- The error `γ |S|` of the parent is at most `α u / 2`, and `u ≥ 128/α`. -/
theorem Cor75Hyp.bound (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {q i r : ℕ} (hq : q < ℓ) (hi : i < k ^ q) (hr : r < k) (j : Fin 3) :
    γ * #(Pt q i) ≤ α / 2 * #(cls part (Pt (q + 1) (k * i + r)) j) ∧
      128 / α ≤ #(cls part (Pt (q + 1) (k * i + r)) j) := by
  have hk0 : 0 < k := by have := h.hk; omega
  obtain ⟨N, hN, h2k, -⟩ := h.hsize q hq.le i hi
  obtain ⟨N', hN', -, hN'b⟩ := h.hsize (q + 1) hq (k * i + r) (h.child_lt hi hr)
  refine ⟨?_, by rw [hN' j]; exact hN'b⟩
  have hc := h.hsz q hq i hi N hN r hr j
  have hcN : N / k ≤ (eqSizes N k).getD r 0 := by
    rcases getD_eqSizes_mem (N := N) hk0 hr with h' | h' <;> rw [h']
    exact Nat.le_succ _
  have hNc : N ≤ 2 * k * (eqSizes N k).getD r 0 := by
    have h1 := Nat.div_add_mod N k
    have h2 := Nat.mod_lt N hk0
    have h3 : k * (N / k) ≤ k * (eqSizes N k).getD r 0 := Nat.mul_le_mul_left _ hcN
    nlinarith
  rw [card_eq_three_mul hN, hc]
  have hNcR : (N : ℝ) ≤ 2 * k * ((eqSizes N k).getD r 0 : ℕ) := by exact_mod_cast hNc
  push_cast
  have := h.hγ
  have := h.hγ0
  nlinarith

theorem Cor75Hyp.level (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {x y : W}
    (hx : x ∈ Pt q i) (hy : y ∈ Pt q i) {r : ℕ} (hr : r < k) (j : Fin 3) :
    |(dg (R (q + 1)) x (cls part (Pt (q + 1) (k * i + r)) j) : ℝ) -
        ρ * dg (crossE Pt k (q + 1) G.edgeFinset) x (cls part (Pt (q + 1) (k * i + r)) j)| ≤
        γ * #(Pt q i) ∧
      (x ≠ y → (codeg (R (q + 1)) x y (cls part (Pt (q + 1) (k * i + r)) j) : ℝ) ≤
        ρ ^ 2 * codeg (crossE Pt k (q + 1) G.edgeFinset) x y (cls part (Pt (q + 1) (k * i + r)) j) +
          γ * #(Pt q i)) ∧
      |(dg (nextE Pt k ℓ (q + 1) G.edgeFinset) y
          (nbIn (R (q + 1)) x (cls part (Pt (q + 1) (k * i + r)) j)) : ℝ) -
        ρ * dg (nextE Pt k ℓ (q + 1) G.edgeFinset) y
          (nbIn (crossE Pt k (q + 1) G.edgeFinset) x (cls part (Pt (q + 1) (k * i + r)) j))| ≤
        γ * #(Pt q i) := by
  have hL := h.hR (q + 1) (by omega) (by omega)
  unfold LevelOK at hL
  simp only [Nat.add_sub_cancel] at hL
  exact (hL.2 i hi x hx y hy).1 _ (mem_image.2 ⟨(r, j), mem_product.2 ⟨mem_range.2 hr,
    mem_univ _⟩, rfl⟩)

/-- **Corollary 7.5 (i).** -/
theorem cor75_i (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {x : W}
    (hx : x ∈ Pt q i) {r : ℕ} (hr : r < k) (j : Fin 3) :
    (dg (R (q + 1)) x (cls part (Pt (q + 1) (k * i + r)) j) : ℝ) ≤
      ρ * dg (crossE Pt k (q + 1) G.edgeFinset) x (cls part (Pt (q + 1) (k * i + r)) j) +
        α * #(cls part (Pt (q + 1) (k * i + r)) j) := by
  have h1 := (h.level hq hi hx hx hr j).1
  have h2 := (h.bound hq hi hr j).1
  have : (0 : ℝ) ≤ #(cls part (Pt (q + 1) (k * i + r)) j) := Nat.cast_nonneg _
  have := h.hα
  rw [abs_le] at h1
  nlinarith

/-- **Corollary 7.5 (ii).** -/
theorem cor75_ii (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {x y : W}
    (hx : x ∈ Pt q i) (hy : y ∈ Pt q i) (hxy : x ≠ y) {r : ℕ} (hr : r < k) (j : Fin 3) :
    (codeg (R (q + 1)) x y (cls part (Pt (q + 1) (k * i + r)) j) : ℝ) ≤
      (ρ ^ 2 + α) * #(cls part (Pt (q + 1) (k * i + r)) j) := by
  have h1 := (h.level hq hi hx hy hr j).2.1 hxy
  have h2 := (h.bound hq hi hr j).1
  have hc : (codeg (crossE Pt k (q + 1) G.edgeFinset) x y (cls part (Pt (q + 1) (k * i + r)) j) : ℝ) ≤
      #(cls part (Pt (q + 1) (k * i + r)) j) := by
    unfold codeg
    exact_mod_cast card_le_card (inter_subset_left.trans (nbIn_subset _ _ _))
  have : (0 : ℝ) ≤ ρ ^ 2 := sq_nonneg ρ
  have := h.hα
  nlinarith

end Cor75

section Cor75b

variable {part : W → Fin 3} {G : SimpleGraph W} [DecidableRel G.Adj] {n k ℓ : ℕ}
  {α ε ρ γ : ℝ} {Pt : ℕ → ℕ → Finset W} {R : ℕ → Finset (Sym2 W)}

theorem Cor75Hyp.rd_ge (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {v : W} {j : Fin 3} (hj : j ≠ part v) :
    3 / 4 + ε ≤ rd G v (cls part univ j) := by
  unfold rd
  rw [h.hn j, le_div_iff₀ (by exact_mod_cast h.hn0)]
  exact h.hdeg v j hj

theorem Cor75Hyp.rd_eq (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {v : W} {j j' : Fin 3} (hj : j ≠ part v) (hj' : j' ≠ part v) :
    rd G v (cls part univ j) = rd G v (cls part univ j') := by
  unfold rd
  rw [h.hdiv v j j' hj hj', h.hn j, h.hn j']

theorem Cor75Hyp.nbIn_out (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {q i r : ℕ} (hq : q < ℓ) (hi : i < k ^ q) (hr : r < k) {x : W}
    (hx : x ∉ Pt (q + 1) (k * i + r)) (j : Fin 3) :
    nbIn (crossE Pt k (q + 1) G.edgeFinset) x (cls part (Pt (q + 1) (k * i + r)) j) =
      nbIn G.edgeFinset x (cls part (Pt (q + 1) (k * i + r)) j) :=
  nbIn_crossE_outside _ (h.hlev (q + 1) hq).1 (h.child_lt hi hr) hx (cls_subset _ _ _)

/-- **Corollary 7.5 (iii).** -/
theorem cor75_iii (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {x : W}
    (hx : x ∈ Pt q i) {r r' : ℕ} (hr : r < k) (hr' : r' < k) {j j' : Fin 3}
    (hxU : x ∉ Pt (q + 1) (k * i + r)) (hxU' : x ∉ Pt (q + 1) (k * i + r'))
    (hj : j ≠ part x) (hj' : j' ≠ part x) :
    |(dg (R (q + 1)) x (cls part (Pt (q + 1) (k * i + r)) j) : ℝ) -
      dg (R (q + 1)) x (cls part (Pt (q + 1) (k * i + r')) j')| ≤
      3 * α * #(cls part (Pt (q + 1) (k * i + r)) j) := by
  have hk0 : 0 < k := by have := h.hk; omega
  have hα := h.hα
  have hρ0 := h.hρ0
  have hρ1 : ρ ≤ 1 := by have := h.hρ; linarith
  have hdgx : dg (crossE Pt k (q + 1) G.edgeFinset) x (cls part (Pt (q + 1) (k * i + r)) j) =
      dg G.edgeFinset x (cls part (Pt (q + 1) (k * i + r)) j) := by
    unfold dg; rw [h.nbIn_out hq hi hr hxU j]
  have hdgx' : dg (crossE Pt k (q + 1) G.edgeFinset) x (cls part (Pt (q + 1) (k * i + r')) j') =
      dg G.edgeFinset x (cls part (Pt (q + 1) (k * i + r')) j') := by
    unfold dg; rw [h.nbIn_out hq hi hr' hxU' j']
  have h1 := (h.level hq hi hx hx hr j).1
  have h2 := (h.level hq hi hx hx hr' j').1
  rw [hdgx, dg_edgeFinset] at h1
  rw [hdgx', dg_edgeFinset] at h2
  have hb := h.bound hq hi hr j
  have hb' := h.bound hq hi hr' j'
  -- the sizes of the two cells differ by at most one
  obtain ⟨N, hN, -, -⟩ := h.hsize q hq.le i hi
  have hsz1 := h.hsz q hq i hi N hN r hr j
  have hsz2 := h.hsz q hq i hi N hN r' hr' j'
  have hu : |((#(cls part (Pt (q + 1) (k * i + r)) j) : ℕ) : ℝ) -
      #(cls part (Pt (q + 1) (k * i + r')) j')| ≤ 1 := by
    rw [hsz1, hsz2]
    rcases getD_eqSizes_mem (N := N) hk0 hr with e | e <;>
      rcases getD_eqSizes_mem (N := N) hk0 hr' with e' | e' <;> rw [e, e'] <;> push_cast <;>
      norm_num [abs_le]
  -- densities
  have hd := h.hchild q hq i hi r hr x hx j
  have hd' := h.hchild q hq i hi r' hr' x hx j'
  rw [h.rd_eq hj' hj] at hd'
  have hab : |rd G x (cls part (Pt (q + 1) (k * i + r)) j) -
      rd G x (cls part (Pt (q + 1) (k * i + r')) j')| ≤ α := by
    calc _ ≤ |rd G x (cls part (Pt (q + 1) (k * i + r)) j) - rd G x (cls part univ j)| +
          |rd G x (cls part univ j) - rd G x (cls part (Pt (q + 1) (k * i + r')) j')| :=
          abs_sub_le _ _ _
      _ ≤ α / 2 + α / 2 := add_le_add hd (by rw [abs_sub_comm]; exact hd')
      _ = α := by ring
  set u : ℝ := ((#(cls part (Pt (q + 1) (k * i + r)) j) : ℕ) : ℝ) with hudef
  set u' : ℝ := ((#(cls part (Pt (q + 1) (k * i + r')) j') : ℕ) : ℝ) with hu'def
  set dT : ℝ := ((#((cls part (Pt (q + 1) (k * i + r)) j).filter (G.Adj x)) : ℕ) : ℝ)
    with hdTdef
  set dT' : ℝ := ((#((cls part (Pt (q + 1) (k * i + r')) j').filter (G.Adj x)) : ℕ) : ℝ)
    with hdT'def
  have hu0 : 0 < u := lt_of_lt_of_le (div_pos (by norm_num) hα) hb.2
  have hu0' : 0 < u' := lt_of_lt_of_le (div_pos (by norm_num) hα) hb'.2
  have er : rd G x (cls part (Pt (q + 1) (k * i + r)) j) = dT / u := rfl
  have er' : rd G x (cls part (Pt (q + 1) (k * i + r')) j') = dT' / u' := rfl
  rw [er, er'] at hab
  have hb1 : dT' / u' ≤ 1 := by
    rw [div_le_one hu0', hdT'def, hu'def]
    exact_mod_cast card_filter_le _ _
  have hb0 : 0 ≤ dT' / u' := by positivity
  have hdiff : |dT - dT'| ≤ α * u + 1 := by
    have e : dT - dT' = (dT / u - dT' / u') * u + dT' / u' * (u - u') := by
      field_simp
      ring
    rw [e]
    calc |(dT / u - dT' / u') * u + dT' / u' * (u - u')|
        ≤ |(dT / u - dT' / u') * u| + |dT' / u' * (u - u')| := abs_add_le _ _
      _ = |dT / u - dT' / u'| * u + dT' / u' * |u - u'| := by
          rw [abs_mul, abs_mul, abs_of_pos hu0, abs_of_nonneg hb0]
      _ ≤ α * u + 1 * 1 := by gcongr
      _ = α * u + 1 := by ring
  have hαu : 1 ≤ α * u := by
    have h3 := hb.2
    rw [div_le_iff₀ hα] at h3
    linarith
  rw [abs_le] at h1 h2 hdiff ⊢
  have hγS : γ * #(Pt q i) ≤ α / 2 * u := hb.1
  have h3 : ρ * (dT - dT') ≤ α * u + 1 :=
    (mul_le_mul_of_nonneg_left hdiff.2 hρ0.le).trans (by nlinarith)
  have h4 : -(α * u + 1) ≤ ρ * (dT - dT') := by
    have := mul_le_mul_of_nonneg_left hdiff.1 hρ0.le
    nlinarith
  constructor <;> linarith

/-- **Corollary 7.5 (iv).** -/
theorem cor75_iv (h : Cor75Hyp part G (n := n) (k := k) (ℓ := ℓ) (α := α) (ε := ε)
    (ρ := ρ) (γ := γ) Pt R) {q : ℕ} (hq : q < ℓ) {i : ℕ} (hi : i < k ^ q) {x y : W}
    (hx : x ∈ Pt q i) {r : ℕ} (hr : r < k) {j : Fin 3}
    (hxU : x ∉ Pt (q + 1) (k * i + r)) (hyU : y ∈ Pt (q + 1) (k * i + r))
    (hj : j ≠ part x) (hjy : j ≠ part y) :
    ρ / 2 * dg (crossE Pt k (q + 1) G.edgeFinset) x (cls part (Pt (q + 1) (k * i + r)) j) +
        ρ / 64 * #(cls part (Pt (q + 1) (k * i + r)) j) ≤
      (dg (if q + 1 < ℓ then crossE Pt k (q + 2) G.edgeFinset \ R (q + 2) else G.edgeFinset) y
        (nbIn (R (q + 1)) x (cls part (Pt (q + 1) (k * i + r)) j)) : ℝ) := by
  have hk0 : 0 < k := by have := h.hk; omega
  have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast h.hk
  have hα := h.hα
  have hρ0 := h.hρ0
  have hρ := h.hρ
  have htl : k * i + r < k ^ (q + 1) := h.child_lt hi hr
  have hyS : y ∈ Pt q i := h.hsub q hq i hi r hr hyU
  have hb := h.bound hq hi hr j
  -- names
  obtain ⟨T, hT⟩ : ∃ T, T = cls part (Pt (q + 1) (k * i + r)) j := ⟨_, rfl⟩
  rw [← hT] at hb ⊢
  have hTsub : T ⊆ Pt (q + 1) (k * i + r) := hT ▸ cls_subset _ _ _
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = ((#T : ℕ) : ℝ) := ⟨_, rfl⟩
  rw [← hu] at hb ⊢
  have hu0 : 0 < u := lt_of_lt_of_le (div_pos (by norm_num) hα) hb.2
  have hu128 : 128 ≤ u := by
    have h3 := hb.2
    rw [div_le_iff₀ hα] at h3
    have := h.hα1
    nlinarith
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = γ * #(Pt q i) := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; have := h.hγ0; positivity
  have heu : e ≤ ρ / 256 * u := by
    rw [he]
    have h3 := hb.1
    have h4 : α / 2 * u ≤ ρ / 256 * u :=
      mul_le_mul_of_nonneg_right (by have := h.hαρ; linarith) hu0.le
    linarith
  -- the densities of `x` and `y` into `T`
  obtain ⟨T₀, hT₀⟩ : ∃ T₀, T₀ = nbIn G.edgeFinset x T := ⟨_, rfl⟩
  obtain ⟨dx, hdx⟩ : ∃ dx : ℝ, dx = ((#T₀ : ℕ) : ℝ) := ⟨_, rfl⟩
  have hdx_eq : dx = ((#(T.filter (G.Adj x)) : ℕ) : ℝ) := by
    rw [hdx, hT₀]; exact_mod_cast dg_edgeFinset G x T
  have hdxu : dx ≤ u := by
    rw [hdx_eq, hu]; exact_mod_cast card_filter_le _ _
  have hdx34 : 3 / 4 * u ≤ dx := by
    have hd := h.hchild q hq i hi r hr x hx j
    rw [← hT] at hd
    have hg := h.rd_ge hj
    have er : rd G x T = dx / u := by rw [hdx_eq, hu]; rfl
    rw [er, abs_le] at hd
    have h1 : 3 / 4 + ε - α / 2 ≤ dx / u := by linarith
    rw [le_div_iff₀ hu0] at h1
    have h2 : α / 2 * u ≤ ε * u := mul_le_mul_of_nonneg_right (by have := h.hαε; linarith) hu0.le
    nlinarith
  obtain ⟨dy, hdy⟩ : ∃ dy : ℝ, dy = ((#(T.filter (G.Adj y)) : ℕ) : ℝ) := ⟨_, rfl⟩
  have hdy34 : 3 / 4 * u ≤ dy := by
    have hd := h.hin (q + 1) hq (k * i + r) htl y hyU j
    rw [← hT] at hd
    have hg := h.rd_ge hjy
    have er : rd G y T = dy / u := by rw [hdy, hu]; rfl
    rw [er, abs_le] at hd
    have h1 : 3 / 4 + ε - α / 2 ≤ dy / u := by linarith
    rw [le_div_iff₀ hu0] at h1
    have h2 : α / 2 * u ≤ ε * u := mul_le_mul_of_nonneg_right (by have := h.hαε; linarith) hu0.le
    nlinarith
  -- `y` has at least `dx + dy - u` neighbours in `T₀`
  have hyT₀ : dx + dy - u ≤ (dg G.edgeFinset y T₀ : ℝ) := by
    have hsub1 : T₀ ⊆ T := hT₀ ▸ nbIn_subset _ _ _
    have hsub2 : T.filter (G.Adj y) ⊆ T := filter_subset _ _
    have hci := card_inter_ge hsub1 hsub2
    have heq : T₀ ∩ T.filter (G.Adj y) = T₀.filter (G.Adj y) := by
      ext z
      simp only [mem_inter, mem_filter]
      constructor
      · rintro ⟨h1, -, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, hsub1 h1, h2⟩
    rw [heq] at hci
    rw [dg_edgeFinset]
    have h3 : ((#T₀ + #(T.filter (G.Adj y)) : ℕ) : ℝ) ≤
        ((#(T₀.filter (G.Adj y)) + #T : ℕ) : ℝ) := by exact_mod_cast hci
    push_cast at h3
    rw [hdx, hdy, hu]
    linarith
  -- (b) at level `q + 1`
  have hlv := (h.level hq hi hx hyS hr j).2.2
  rw [h.nbIn_out hq hi hr hxU j, ← hT, ← hT₀, ← he] at hlv
  have hcx : (dg (crossE Pt k (q + 1) G.edgeFinset) x T : ℝ) = dx := by
    rw [hdx, hT₀, hT]
    unfold dg
    rw [h.nbIn_out hq hi hr hxU j]
  rw [hcx]
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = nbIn (R (q + 1)) x T := ⟨_, rfl⟩
  rw [← hT₁] at hlv ⊢
  have hρdx : 3 / 4 * (ρ * u) ≤ ρ * dx := by
    have := mul_le_mul_of_nonneg_left hdx34 hρ0.le
    linarith
  by_cases hlast : q + 1 < ℓ
  · rw [if_pos hlast]
    unfold nextE at hlv
    rw [if_pos hlast, abs_le] at hlv
    -- (c) at level `q + 2`
    have hL := h.hR (q + 2) (by omega) (by omega)
    unfold LevelOK at hL
    simp only [show q + 2 - 1 = q + 1 by omega] at hL
    have htk : (k * i + r) / k = i := by
      rw [Nat.mul_add_div hk0, Nat.div_eq_of_lt hr, add_zero]
    have hT₁mem : T₁ ∈ nbrCells part Pt k (q + 2) (k * i + r) (R (q + 1)) := by
      refine mem_image.2 ⟨(x, j), mem_product.2 ⟨?_, mem_univ _⟩, ?_⟩
      · simp only [show q + 2 - 2 = q by omega, htk]; exact hx
      · rw [hT₁, hT]; rfl
    have hc := (hL.2 (k * i + r) htl y hyU y hyU).2 _ hT₁mem
    have hRsub : R (q + 2) ⊆ crossE Pt k (q + 2) G.edgeFinset := fun e he => (hL.1 e he).1
    have hsd := dg_sdiff_add hRsub y T₁
    -- the part of `y` at level `q + 2`
    obtain ⟨t', ht', hyY⟩ := (h.hlev (q + 2) (by omega)).2 y
    have hloss := dg_le_crossE G.edgeFinset (h.hlev (q + 2) (by omega)).1 ht' hyY T₀
    have ht'k : t' / k < k ^ (q + 1) := by
      rw [Nat.div_lt_iff_lt_mul hk0, ← pow_succ]; exact ht'
    have hpar : t' / k = k * i + r := by
      have hsubY : Pt (q + 2) t' ⊆ Pt (q + 1) (t' / k) := by
        have := h.hsub (q + 1) hlast (t' / k) ht'k (t' % k) (Nat.mod_lt _ hk0)
        rwa [Nat.div_add_mod] at this
      by_contra hne
      exact disjoint_left.1 ((h.hlev (q + 1) hlast.le).1 _ ht'k _ htl hne) (hsubY hyY) hyU
    have hY : #(T₀ ∩ Pt (q + 2) t') ≤ #(cls part (Pt (q + 2) t') j) := by
      refine card_le_card fun z hz => ?_
      obtain ⟨hz0, hzY⟩ := mem_inter.1 hz
      have hzT : z ∈ T := (hT₀ ▸ nbIn_subset _ _ _ : T₀ ⊆ T) hz0
      rw [hT] at hzT
      exact mem_filter.2 ⟨hzY, part_of_mem_cls hzT⟩
    obtain ⟨NU, hNU, -, -⟩ := h.hsize (q + 1) hlast.le (k * i + r) htl
    have hYsz : ((#(cls part (Pt (q + 2) t') j) : ℕ) : ℝ) ≤ u / 16 + 1 := by
      have e1 := h.hsz (q + 1) hlast (k * i + r) htl NU hNU (t' % k) (Nat.mod_lt _ hk0) j
      rw [← hpar, Nat.div_add_mod] at e1
      rw [e1]
      have huNU : u = NU := by rw [hu, hT, hNU j]
      have hle : ((NU / k : ℕ) : ℝ) ≤ u / 16 := by
        rw [huNU]
        calc ((NU / k : ℕ) : ℝ) ≤ (NU : ℝ) / k := Nat.cast_div_le
          _ ≤ (NU : ℝ) / 16 := div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by norm_num) hk16
      rcases getD_eqSizes_mem (N := NU) hk0 (Nat.mod_lt t' hk0) with e2 | e2 <;> rw [e2] <;>
        push_cast <;> linarith
    have hURt : ((#(Pt (q + 1) (k * i + r)) : ℕ) : ℝ) ≤ #(Pt q i) := by
      exact_mod_cast card_le_card (h.hsub q hq i hi r hr)
    have hc' : (dg (R (q + 2)) y T₁ : ℝ) ≤ ρ * dg (crossE Pt k (q + 2) G.edgeFinset) y T₁ + e := by
      rw [abs_le] at hc
      have : γ * #(Pt (q + 1) (k * i + r)) ≤ e := by
        rw [he]; exact mul_le_mul_of_nonneg_left hURt h.hγ0
      linarith
    have hsdR : (dg (crossE Pt k (q + 2) G.edgeFinset \ R (q + 2)) y T₁ : ℝ) +
        dg (R (q + 2)) y T₁ = dg (crossE Pt k (q + 2) G.edgeFinset) y T₁ := by exact_mod_cast hsd
    have hlossR : (dg G.edgeFinset y T₀ : ℝ) ≤ dg (crossE Pt k (q + 2) G.edgeFinset) y T₀ +
        ((#(cls part (Pt (q + 2) t') j) : ℕ) : ℝ) := by
      have h1 : (dg G.edgeFinset y T₀ : ℝ) ≤ dg (crossE Pt k (q + 2) G.edgeFinset) y T₀ +
          ((#(T₀ ∩ Pt (q + 2) t') : ℕ) : ℝ) := by exact_mod_cast hloss
      have h2 : ((#(T₀ ∩ Pt (q + 2) t') : ℕ) : ℝ) ≤ #(cls part (Pt (q + 2) t') j) := by
        exact_mod_cast hY
      linarith
    -- assemble
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (dg (crossE Pt k (q + 2) G.edgeFinset) y T₀ : ℝ) := ⟨_, rfl⟩
    obtain ⟨Z, hZ⟩ : ∃ Z : ℝ, Z = (dg (crossE Pt k (q + 2) G.edgeFinset) y T₁ : ℝ) := ⟨_, rfl⟩
    rw [← hX] at hlossR hlv
    rw [← hZ] at hlv hc' hsdR
    have hXl : dx - 5 / 16 * u - 1 ≤ X := by linarith
    have hZl : ρ * X - e ≤ Z := by linarith [hlv.1]
    have hfin : (1 - ρ) * Z - e ≤
        (dg (crossE Pt k (q + 2) G.edgeFinset \ R (q + 2)) y T₁ : ℝ) := by linarith
    set A : ℝ := ρ * (dx - 5 / 16 * u - 1) - e with hA
    have hAZ : A ≤ Z := by
      have := mul_le_mul_of_nonneg_left hXl hρ0.le
      linarith
    have hAZ' : (1 - ρ) * A ≤ (1 - ρ) * Z := mul_le_mul_of_nonneg_left hAZ (by linarith)
    have hAup : A ≤ ρ * u := by
      have : ρ * (dx - 5 / 16 * u - 1) ≤ ρ * u :=
        mul_le_mul_of_nonneg_left (by linarith) hρ0.le
      linarith
    have hρA : ρ * A ≤ ρ * u / 32 := by
      have h1 := mul_le_mul_of_nonneg_left hAup hρ0.le
      have h2 : ρ * (ρ * u) ≤ 1 / 32 * (ρ * u) :=
        mul_le_mul_of_nonneg_right hρ (by positivity)
      linarith
    have hρu : ρ ≤ ρ * u / 128 := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ u / 128 by linarith) hρ0.le
      linarith
    have heu' : e ≤ ρ * u / 256 := by linarith
    have hAe : A = ρ * dx - 5 / 16 * (ρ * u) - ρ - e := by rw [hA]; ring
    have e1 : (1 - ρ) * Z = Z - ρ * Z := by ring
    have e2 : (1 - ρ) * A = A - ρ * A := by ring
    have g : ρ / 2 * dx + ρ / 64 * u = ρ * dx / 2 + ρ * u / 64 := by ring
    rw [g]
    linarith [hfin, hAZ', hAe, hρA, hρu, heu', hρdx, e1, e2]
  · rw [if_neg hlast]
    unfold nextE at hlv
    rw [if_neg hlast, abs_le] at hlv
    have h1 : ρ * (dx - u / 4) ≤ ρ * (dg G.edgeFinset y T₀ : ℝ) :=
      mul_le_mul_of_nonneg_left (by linarith) hρ0.le
    linarith

end Cor75b

end BKLOT
