/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma64

/-!
# Edge counts of a divisible tripartite graph, and the enumeration of edges by type

For a valid expansion input `J` (tripartite and `K₃`-divisible), double counting the edges between
two classes from the vertices of one of them shows that the three types of edges (the edges missing
class `t`, for `t : Fin 3`) are equally many, say `hcnt`. Hence there is an enumeration `idx` of the
edges of each type onto `range hcnt`, as required by `EInput.MValid`.
-/

@[expose] public section

open Finset

namespace BKLOT

theorem third_eq_iff {a b i j : Fin 3} (hab : a ≠ b) (hij : i ≠ j) (h : third a b = third i j) :
    (a = i ∧ b = j) ∨ (a = j ∧ b = i) := by
  revert a b i j; decide

namespace EInput

variable {J : EInput}

theorem typ_mk (x y : ℕ) : J.typ s(x, y) = third (J.c x) (J.c y) := by
  unfold typ clo chi
  rw [lo_mk, hi_mk]
  rcases le_total x y with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, third_comm]

/-- The neighbours of `x` in class `j`. -/
def nbG (J : EInput) (x : ℕ) (j : Fin 3) : Finset ℕ :=
  (supp J.G).filter fun y => s(x, y) ∈ J.G ∧ J.c y = j

/-- The number of edges of type `0`. -/
def hcnt (J : EInput) : ℕ := #(J.G.filter fun e => J.typ e = 0)

variable (hJ : J.Valid)
include hJ

/-- Double counting the edges between classes `i` and `j` from class `i`. -/
theorem card_typ_third {i j : Fin 3} (hij : i ≠ j) :
    #(J.G.filter fun e => J.typ e = third i j) =
      ∑ x ∈ (supp J.G).filter (fun x => J.c x = i), #(J.nbG x j) := by
  classical
  calc #(J.G.filter fun e => J.typ e = third i j)
      = #((supp J.G).filter (fun x => J.c x = i) |>.sigma fun x => J.nbG x j) := by
        symm
        refine card_bij (fun a _ => s(a.1, a.2)) ?_ ?_ ?_
        · rintro ⟨x, y⟩ ha
          simp only [mem_sigma, mem_filter, nbG] at ha
          obtain ⟨⟨-, hx⟩, -, hxy, hy⟩ := ha
          exact mem_filter.2 ⟨hxy, by rw [typ_mk, hx, hy]⟩
        · rintro ⟨x, y⟩ ha ⟨x', y'⟩ ha' h
          simp only [mem_sigma, mem_filter, nbG] at ha ha'
          rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · rfl
          · exact absurd (ha.1.2.symm.trans ha'.2.2.2) hij
        · intro e he
          obtain ⟨heG, het⟩ := mem_filter.1 he
          induction e using Sym2.ind with
          | _ p q =>
            have hp : p ∈ supp J.G := mem_supp.2 ⟨_, heG, Sym2.mem_mk_left _ _⟩
            have hq : q ∈ supp J.G := mem_supp.2 ⟨_, heG, Sym2.mem_mk_right _ _⟩
            have heG' : s(q, p) ∈ J.G := by rwa [Sym2.eq_swap]
            rw [typ_mk] at het
            rcases third_eq_iff (hJ.cross p q heG) hij het with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨⟨p, q⟩, by simp [nbG, hp, hq, heG, h1, h2], rfl⟩
            · exact ⟨⟨q, p⟩, by simp [nbG, hp, hq, heG', h1, h2], Sym2.eq_swap⟩
    _ = _ := card_sigma _ _

theorem card_typ_succ (i : Fin 3) :
    #(J.G.filter fun e => J.typ e = third i (i + 1)) =
      #(J.G.filter fun e => J.typ e = third i (i + 2)) := by
  rw [card_typ_third hJ (by revert i; decide), card_typ_third hJ (by revert i; decide)]
  refine sum_congr rfl fun x hx => ?_
  obtain ⟨hxs, hxc⟩ := mem_filter.1 hx
  have := hJ.divisible x hxs
  rw [hxc] at this
  exact this

/-- **The three types of edges are equally many.** -/
theorem card_typ_eq (t : Fin 3) : #(J.G.filter fun e => J.typ e = t) = J.hcnt := by
  have h0 := card_typ_succ hJ 0
  have h1 := card_typ_succ hJ 1
  have e1 : third 0 (0 + 1) = 2 := by decide
  have e2 : third 0 (0 + 2) = 1 := by decide
  have e3 : third 1 (1 + 1) = 0 := by decide
  have e4 : third 1 (1 + 2) = 2 := by decide
  rw [e1, e2] at h0
  rw [e3, e4] at h1
  unfold hcnt
  rcases (show t = 0 ∨ t = 1 ∨ t = 2 by revert t; decide) with rfl | rfl | rfl <;> omega

/-- **An enumeration of the edges of each type onto `range hcnt`.** -/
theorem exists_idx : ∃ idx : Sym2 ℕ → ℕ, (∀ e ∈ J.G, idx e < J.hcnt) ∧
    (∀ e ∈ J.G, ∀ e' ∈ J.G, J.typ e = J.typ e' → idx e = idx e' → e = e') ∧
    (∀ t, ∀ k < J.hcnt, ∃ e ∈ J.G, J.typ e = t ∧ idx e = k) := by
  classical
  let eqv : ∀ t, J.G.filter (fun e => J.typ e = t) ≃ Fin J.hcnt := fun t =>
    (J.G.filter fun e => J.typ e = t).equivFinOfCardEq (card_typ_eq hJ t)
  let idx : Sym2 ℕ → ℕ := fun e =>
    if he : e ∈ J.G then (eqv (J.typ e) ⟨e, mem_filter.2 ⟨he, rfl⟩⟩ : ℕ) else 0
  have spec : ∀ e (he : e ∈ J.G) t (ht : J.typ e = t),
      idx e = eqv t ⟨e, mem_filter.2 ⟨he, ht⟩⟩ := by
    intro e he t ht
    subst ht
    simp only [idx, he, ↓reduceDIte]
  refine ⟨idx, fun e he => ?_, fun e he e' he' ht hi => ?_, fun t k hk => ?_⟩
  · rw [spec e he _ rfl]; exact Fin.isLt _
  · rw [spec e he _ rfl, spec e' he' _ ht.symm] at hi
    exact congrArg Subtype.val ((eqv _).injective (Fin.ext hi))
  · obtain ⟨⟨e, he⟩, hk'⟩ := (eqv t).surjective ⟨k, hk⟩
    obtain ⟨heG, het⟩ := mem_filter.1 he
    refine ⟨e, heG, het, ?_⟩
    rw [spec e heG t het, hk']

end EInput

end BKLOT
