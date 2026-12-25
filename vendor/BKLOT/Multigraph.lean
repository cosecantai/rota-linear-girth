/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fin.Basic

/-!
# Irreducible `K₃`-divisible multigraphs (Proposition 10.2 of BKLOT, for triangles)

The vertices of `K₃(k)` are the pairs `(i, j)` (part `i < k`, class `j < 3`). A multigraph on them
gives a multiplicity to every pair; only pairs of vertices in different classes count, and each such
pair is read off the ordered pair whose first vertex has the smaller class. A multigraph is
`K₃`-divisible if every vertex has the same degree into the two other classes, and *irreducible* if
it is nonzero, divisible, and has no nonzero divisible proper sub-multigraph, i.e. it is a minimal
element of the nonzero divisible multigraphs.

By Dickson's lemma (`Pi.wellQuasiOrderedLE`) the minimal elements, which form an antichain, are
finitely many (Proposition 10.2), so their multiplicities are bounded; and every divisible multigraph
is a sum of irreducible ones.
-/

@[expose] public section

open Finset

namespace BKLOT

/-- The vertices of `K₃(k)`: part `i`, class `j`. -/
abbrev KVert (k : ℕ) := Fin k × Fin 3

/-- Multigraphs on `K₃(k)`, as multiplicities of ordered pairs. -/
abbrev MG (k : ℕ) := KVert k × KVert k → ℕ

namespace MG

variable {k : ℕ}

/-- The multiplicity of the pair `v u`. -/
def val (m : MG k) (v u : KVert k) : ℕ :=
  if v.2 < u.2 then m (v, u) else if u.2 < v.2 then m (u, v) else 0

/-- The degree of `v` into class `j`. -/
def deg (m : MG k) (v : KVert k) (j : Fin 3) : ℕ := ∑ i : Fin k, m.val v (i, j)

/-- `K₃`-divisibility. -/
def Divisible (m : MG k) : Prop :=
  ∀ v : KVert k, ∀ j j' : Fin 3, j ≠ v.2 → j' ≠ v.2 → m.deg v j = m.deg v j'

/-- Irreducible divisible multigraphs. -/
def Irreducible (m : MG k) : Prop :=
  m ≠ 0 ∧ m.Divisible ∧ ∀ m' : MG k, m' ≠ 0 → m'.Divisible → m' ≤ m → m' = m

/-- The total multiplicity. -/
def total (m : MG k) : ℕ := ∑ e, m e

theorem val_sub {m m' : MG k} (v u : KVert k) : (m - m').val v u = m.val v u - m'.val v u := by
  unfold val
  split_ifs <;> simp

theorem val_le {m m' : MG k} (h : m' ≤ m) (v u : KVert k) : m'.val v u ≤ m.val v u := by
  unfold val
  split_ifs
  · exact h _
  · exact h _
  · exact le_rfl

theorem deg_sub {m m' : MG k} (h : m' ≤ m) (v : KVert k) (j : Fin 3) :
    (m - m').deg v j = m.deg v j - m'.deg v j := by
  unfold deg
  simp_rw [val_sub]
  exact sum_tsub_distrib _ fun i _ => val_le h _ _

theorem Divisible.sub {m m' : MG k} (hm : m.Divisible) (hm' : m'.Divisible) (h : m' ≤ m) :
    (m - m').Divisible := fun v j j' hj hj' => by
  rw [deg_sub h, deg_sub h, hm v j j' hj hj', hm' v j j' hj hj']

theorem Divisible.zero : (0 : MG k).Divisible := fun v j j' _ _ => by
  simp [deg, val]

theorem Divisible.add {m m' : MG k} (hm : m.Divisible) (hm' : m'.Divisible) :
    (m + m').Divisible := fun v j j' hj hj' => by
  have hv : ∀ u, (m + m').val v u = m.val v u + m'.val v u := fun u => by
    unfold val; split_ifs <;> simp
  have hd : ∀ j, (m + m').deg v j = m.deg v j + m'.deg v j := fun j => by
    unfold deg; simp_rw [hv]; exact sum_add_distrib
  rw [hd, hd, hm v j j' hj hj', hm' v j j' hj hj']

/-- **Proposition 10.2**: there are finitely many irreducible divisible multigraphs. -/
theorem finite_irreducible : {m : MG k | m.Irreducible}.Finite := by
  refine WellQuasiOrderedLE.finite_of_isAntichain fun a ha b hb hne hab => hne ?_
  exact hb.2.2 a ha.1 ha.2.1 hab

/-- **Proposition 10.2**: the multiplicities of irreducible multigraphs are bounded. -/
theorem exists_bound (k : ℕ) : ∃ N : ℕ, ∀ m : MG k, m.Irreducible → ∀ e, m e ≤ N := by
  classical
  obtain hfin := (finite_irreducible (k := k))
  refine ⟨hfin.toFinset.sup fun m => univ.sup m, fun m hm e => ?_⟩
  calc m e ≤ univ.sup m := le_sup (f := m) (mem_univ e)
    _ ≤ hfin.toFinset.sup fun m => univ.sup m :=
        le_sup (f := fun m : MG k => univ.sup m) (hfin.mem_toFinset.2 hm)

theorem total_pos {m : MG k} (hm : m ≠ 0) : 0 < m.total := by
  obtain ⟨e, he⟩ : ∃ e, m e ≠ 0 := by
    by_contra h
    push_neg at h
    exact hm (funext h)
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero he) (single_le_sum (fun _ _ => Nat.zero_le _)
    (mem_univ e))

theorem total_sub {m m' : MG k} (h : m' ≤ m) : (m - m').total = m.total - m'.total := by
  unfold total
  exact sum_tsub_distrib _ fun e _ => h e

/-- **Every divisible multigraph is a sum of irreducible ones.** -/
theorem exists_decomp : ∀ m : MG k, m.Divisible →
    ∃ L : List (MG k), (∀ I ∈ L, I.Irreducible) ∧ L.sum = m := by
  classical
  intro m
  induction hT : m.total using Nat.strong_induction_on generalizing m with
  | _ T ih =>
    intro hm
    by_cases hm0 : m = 0
    · exact ⟨[], by simp, by simp [hm0]⟩
    -- a minimal nonzero divisible multigraph below `m`
    let S : Set (MG k) := {m' | m' ≠ 0 ∧ m'.Divisible ∧ m' ≤ m}
    obtain ⟨m₀, ⟨hm₀0, hm₀d, hm₀m⟩, hmin⟩ :=
      (wellFounded_lt (α := MG k)).has_min S ⟨m, hm0, hm, le_rfl⟩
    have hirr : m₀.Irreducible := by
      refine ⟨hm₀0, hm₀d, fun m' h0 hd hle => ?_⟩
      by_contra hne
      exact hmin m' ⟨h0, hd, hle.trans hm₀m⟩ (lt_of_le_of_ne hle hne)
    have htot : (m - m₀).total < T := by
      rw [total_sub hm₀m, ← hT]
      have := total_pos hm₀0
      have : m₀.total ≤ m.total := sum_le_sum fun e _ => hm₀m e
      omega
    obtain ⟨L, hL, hsum⟩ := ih _ htot (m - m₀) rfl (hm.sub hm₀d hm₀m)
    refine ⟨m₀ :: L, fun I hI => ?_, ?_⟩
    · rcases List.mem_cons.1 hI with rfl | hI
      · exact hirr
      · exact hL I hI
    · rw [List.sum_cons, hsum]
      funext e
      simp only [Pi.add_apply, Pi.sub_apply]
      exact Nat.add_sub_cancel' (hm₀m e)

end MG

end BKLOT
