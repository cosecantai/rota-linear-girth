/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Labelled embeddings (Section 5 of Barber–Kühn–Lo–Osthus–Taylor)

A gadget is an edge set `A` on `ℕ`. Its vertices below `b` are the *roots*, placed in advance
by `f₀`; every other vertex `v` carries a *label* `L v`, a set of vertices of the host graph that
it must be mapped into (in the partite setting, a vertex class or a part `U^i_j` of a partition).
If every vertex has at most `d` smaller neighbours in `A`, and every set `S` of at most `d` host
vertices has, inside each label, more than `|F| + |V(A)|` common neighbours, then `A` embeds
greedily, injectively, compatibly with the labels and avoiding the forbidden set `F`.

This is the single-gadget core of Lemma 5.2 of the article; it generalizes the unlabelled greedy
embedding of the author's non-partite development (`BKLO.exists_embedding`), whose definitions
`supp`, `backNbrs`, `NatDegen` and `Touches` are reproduced here.
-/

@[expose] public section

open Finset

namespace BKLOT

/-- The set of vertices incident to some edge of `E`. -/
def supp (E : Finset (Sym2 ℕ)) : Finset ℕ := E.biUnion Sym2.toFinset

@[simp] theorem mem_supp {E : Finset (Sym2 ℕ)} {v : ℕ} :
    v ∈ supp E ↔ ∃ e ∈ E, v ∈ e := by
  simp [supp]

/-- Every edge of `A` has an endpoint `≥ b`: no edge joins two roots. -/
def Touches (b : ℕ) (A : Finset (Sym2 ℕ)) : Prop := ∀ e ∈ A, ∃ v ∈ e, b ≤ v

/-- The `A`-neighbours of `v` that are smaller than `v`. -/
def backNbrs (A : Finset (Sym2 ℕ)) (v : ℕ) : Finset ℕ :=
  (supp A).filter (fun u => u < v ∧ s(u, v) ∈ A)

@[simp] theorem mem_backNbrs {A : Finset (Sym2 ℕ)} {v u : ℕ} :
    u ∈ backNbrs A v ↔ u < v ∧ s(u, v) ∈ A := by
  simp only [backNbrs, Finset.mem_filter, mem_supp]
  constructor
  · rintro ⟨-, h⟩; exact h
  · rintro ⟨h1, h2⟩; exact ⟨⟨_, h2, by simp⟩, h1, h2⟩

/-- **Back-degeneracy.** Every vertex of `A` has at most `d` neighbours smaller than itself. -/
def NatDegen (d : ℕ) (A : Finset (Sym2 ℕ)) : Prop := ∀ v : ℕ, (backNbrs A v).card ≤ d

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common neighbourhood of a finite set `S` of vertices. -/
def commonNbrs (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  Finset.univ.filter (fun w => ∀ s ∈ S, G.Adj s w)

/-- The greedy labelled embedding, run up to level `k`. -/
theorem embed_lab_aux (G : SimpleGraph V) [DecidableRel G.Adj]
    {d b : ℕ} {A : Finset (Sym2 ℕ)} (hdeg : NatDegen d A) (hloop : ∀ e ∈ A, ¬ e.IsDiag)
    (htouch : Touches b A) (f₀ : ℕ → V) (L : ℕ → Finset V) (F : Finset V)
    (hinj₀ : ∀ u ∈ supp A, ∀ v ∈ supp A, u < b → v < b → f₀ u = f₀ v → u = v)
    (hroom : ∀ v ∈ supp A, b ≤ v → ∀ S : Finset V, S.card ≤ d →
      F.card + (supp A).card < (commonNbrs G S ∩ L v).card) :
    ∀ k : ℕ, ∃ f : ℕ → V,
      (∀ v, v < b → f v = f₀ v) ∧
      (∀ v ∈ supp A, b ≤ v → v < k → f v ∉ F ∧ f v ∈ L v) ∧
      (∀ u ∈ supp A, ∀ v ∈ supp A, u < k → v < k → f u = f v → u = v) ∧
      (∀ e ∈ A, (∀ v ∈ e, v < k) → Sym2.map f e ∈ G.edgeFinset) := by
  classical
  intro k
  induction k with
  | zero =>
    exact ⟨f₀, fun v _ => rfl, fun v _ _ h => absurd h (by omega),
      fun u _ v _ h => absurd h (by omega), fun e he hlt => by
        induction e using Sym2.ind with
        | _ x y => exact absurd (hlt x (by simp)) (by omega)⟩
  | succ k ih =>
    obtain ⟨f, hfb, hfF, hfinj, hfe⟩ := ih
    by_cases hk : k ∈ supp A ∧ b ≤ k
    · obtain ⟨hkA, hkb⟩ := hk
      set S : Finset V := (backNbrs A k).image f with hS
      have hScard : S.card ≤ d := le_trans Finset.card_image_le (hdeg k)
      set Bad : Finset V := F ∪ ((supp A).filter (fun v => v < k)).image f with hBad
      have hBadcard : Bad.card < (commonNbrs G S ∩ L k).card := by
        refine lt_of_le_of_lt (le_trans (Finset.card_union_le _ _) ?_) (hroom k hkA hkb S hScard)
        exact Nat.add_le_add_left (le_trans Finset.card_image_le (Finset.card_filter_le _ _)) _
      obtain ⟨w, hw, hwBad⟩ : ∃ w ∈ commonNbrs G S ∩ L k, w ∉ Bad := by
        by_contra hcon
        push_neg at hcon
        exact absurd (Finset.card_le_card (fun x hx => hcon x hx)) (by omega)
      have hwN : w ∈ commonNbrs G S := (Finset.mem_inter.1 hw).1
      have hwL : w ∈ L k := (Finset.mem_inter.1 hw).2
      refine ⟨Function.update f k w, ?_, ?_, ?_, ?_⟩
      · intro v hv
        rw [Function.update_of_ne (show v ≠ k by omega)]
        exact hfb v hv
      · intro v hvA hvb hvk
        rcases Nat.lt_succ_iff_lt_or_eq.1 hvk with h | rfl
        · rw [Function.update_of_ne (show v ≠ k by omega)]; exact hfF v hvA hvb h
        · rw [Function.update_self]
          exact ⟨fun hc => hwBad (Finset.mem_union_left _ hc), hwL⟩
      · intro u huA v hvA huk hvk heq
        by_cases hu : u = k <;> by_cases hv : v = k
        · rw [hu, hv]
        · subst hu
          rw [Function.update_self, Function.update_of_ne hv] at heq
          refine absurd ?_ hwBad
          rw [heq]
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨hvA, by omega⟩))
        · subst hv
          rw [Function.update_self, Function.update_of_ne hu] at heq
          refine absurd ?_ hwBad
          rw [← heq]
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem f (Finset.mem_filter.2 ⟨huA, by omega⟩))
        · rw [Function.update_of_ne hu, Function.update_of_ne hv] at heq
          exact hfinj u huA v hvA (by omega) (by omega) heq
      · intro e heA hlt
        induction e using Sym2.ind with
        | _ x y =>
          have hxA : x ∈ supp A := mem_supp.2 ⟨_, heA, by simp⟩
          have hyA : y ∈ supp A := mem_supp.2 ⟨_, heA, by simp⟩
          have hxy : x ≠ y := fun h => hloop _ heA (by simp [h])
          have hx : x < k + 1 := hlt x (by simp)
          have hy : y < k + 1 := hlt y (by simp)
          by_cases hxk : x = k
          · subst hxk
            have hyk : y < x := by omega
            have hyb : y ∈ backNbrs A x :=
              Finset.mem_filter.2 ⟨hyA, hyk, by rw [Sym2.eq_swap]; exact heA⟩
            have hadj : G.Adj (f y) w := by
              simp only [commonNbrs, Finset.mem_filter] at hwN
              exact hwN.2 (f y) (Finset.mem_image_of_mem f hyb)
            simp only [Sym2.map_mk, Function.update_self,
              Function.update_of_ne (show y ≠ x by omega), SimpleGraph.mem_edgeFinset,
              SimpleGraph.mem_edgeSet]
            exact hadj.symm
          · by_cases hyk : y = k
            · subst hyk
              have hxk' : x < y := by omega
              have hxb : x ∈ backNbrs A y := Finset.mem_filter.2 ⟨hxA, hxk', heA⟩
              have hadj : G.Adj (f x) w := by
                simp only [commonNbrs, Finset.mem_filter] at hwN
                exact hwN.2 (f x) (Finset.mem_image_of_mem f hxb)
              simp only [Sym2.map_mk, Function.update_self,
                Function.update_of_ne (show x ≠ y by omega), SimpleGraph.mem_edgeFinset,
                SimpleGraph.mem_edgeSet]
              exact hadj
            · have hprev := hfe _ heA (by
                intro v hv
                simp only [Sym2.mem_iff] at hv
                rcases hv with rfl | rfl <;> omega)
              simpa only [Sym2.map_mk, Function.update_of_ne hxk,
                Function.update_of_ne hyk] using hprev
    · by_cases hkA : k ∈ supp A
      · have hkb : k < b := by by_contra h; exact hk ⟨hkA, by omega⟩
        refine ⟨f, hfb, ?_, ?_, ?_⟩
        · intro v hvA hvb hvk; exact absurd hvb (by omega)
        · intro u huA v hvA huk hvk heq
          have hub : u < b := by omega
          have hvb : v < b := by omega
          rw [hfb u hub, hfb v hvb] at heq
          exact hinj₀ u huA v hvA hub hvb heq
        · intro e heA hlt
          obtain ⟨x, hx, hxb⟩ := htouch e heA
          exact absurd (hlt x hx) (by omega)
      · have hlt' : ∀ v ∈ supp A, v < k + 1 → v < k := by
          intro v hvA hvk
          rcases Nat.lt_succ_iff_lt_or_eq.1 hvk with h | rfl
          · exact h
          · exact absurd hvA hkA
        refine ⟨f, hfb, ?_, ?_, ?_⟩
        · intro v hvA hvb hvk
          exact hfF v hvA hvb (hlt' v hvA hvk)
        · intro u huA v hvA huk hvk heq
          exact hfinj u huA v hvA (hlt' u huA huk) (hlt' v hvA hvk) heq
        · intro e heA hlt
          refine hfe e heA fun v hv => ?_
          exact hlt' v (mem_supp.2 ⟨_, heA, hv⟩) (hlt v hv)

/-- **Labelled embedding (single gadget).** Let `A` be a loopless edge set on `ℕ` whose roots
(the vertices below `b`) span no edge and in which every vertex has at most `d` smaller
neighbours. Let `f₀` place the roots injectively and let `L v` be the label of each free vertex
`v`. If for every free vertex `v` every set of at most `d` host vertices has more than
`|F| + |V(A)|` common neighbours in `L v`, then `A` embeds into `G` extending `f₀`, injectively,
with every free vertex `v` mapped into `L v \ F`. -/
theorem exists_labelled_embedding (G : SimpleGraph V) [DecidableRel G.Adj]
    {d b : ℕ} {A : Finset (Sym2 ℕ)} (hdeg : NatDegen d A) (hloop : ∀ e ∈ A, ¬ e.IsDiag)
    (htouch : Touches b A) (f₀ : ℕ → V) (L : ℕ → Finset V) (F : Finset V)
    (hinj₀ : ∀ u ∈ supp A, ∀ v ∈ supp A, u < b → v < b → f₀ u = f₀ v → u = v)
    (hroom : ∀ v ∈ supp A, b ≤ v → ∀ S : Finset V, S.card ≤ d →
      F.card + (supp A).card < (commonNbrs G S ∩ L v).card) :
    ∃ f : ℕ → V,
      (∀ v, v < b → f v = f₀ v) ∧
      (∀ v ∈ supp A, b ≤ v → f v ∉ F ∧ f v ∈ L v) ∧
      (∀ u ∈ supp A, ∀ v ∈ supp A, f u = f v → u = v) ∧
      (∀ e ∈ A, Sym2.map f e ∈ G.edgeFinset) := by
  classical
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ v ∈ supp A, v < N :=
    ⟨(supp A).sup id + 1, fun v hv => Nat.lt_succ_of_le (Finset.le_sup (f := id) hv)⟩
  obtain ⟨f, hfb, hfF, hfinj, hfe⟩ :=
    embed_lab_aux G hdeg hloop htouch f₀ L F hinj₀ hroom N
  refine ⟨f, hfb, fun v hv hvb => hfF v hv hvb (hN v hv), fun u hu v hv =>
    hfinj u hu v hv (hN u hu) (hN v hv), fun e he => ?_⟩
  exact hfe e he fun v hv => hN v (mem_supp.2 ⟨_, he, hv⟩)

end BKLOT
