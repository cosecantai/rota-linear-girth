/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.DegGadget
public import BKLOT.EdgeExists

/-!
# A copy of `θ(D_{x,y})` in the host (Proposition 10.8 of BKLOT, for triangles)

Let `a ≠ b` be two parts. The parts `W¹, W²` of `K₃(3)` are labelled by `P a` and `W³` by `P b`
(`Pab a b`). A copy `D₁` of `θ(D_{x,y})` is the image of `Th (bl 0 oneMG)` under a labelled
embedding `f` sending the roots `w¹_{j₁}, w²_{j₁}` to `x, y`; `D₂ ⊆ D₁` is the image of
`θ(D^{j₁+1}_{x→y})`, i.e. `Th (bl 0 (dMG j₁))`. Then (Proposition 10.8):
* `D₁`, `D₂` and `D₁ - D₂` are `K₃`-divisible;
* in `D₂`, the root `x` has one neighbour in `P b`, of class `j₁ + 2`, the root `y` has one, of class
  `j₁ + 1`, and every other vertex of `P a` has as many neighbours in the two cells of `P b` of the
  other classes.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W]

namespace Theta

/-- The labels of `θ(D)`: `W¹, W²` in `P a`, `W³` in `P b`. -/
def Pab (P : ℕ → Finset W) (a b : ℕ) : ℕ → Finset W := fun i => if i = 2 then P b else P a

/-- The blocks of `θ(D_{x,y})`. -/
def S₁ : Finset ((KVert 3 × KVert 3) × ℕ) := bl 0 oneMG

/-- The blocks of `θ(D^{j₁+1}_{x→y})`. -/
def S₂ (j₁ : Fin 3) : Finset ((KVert 3 × KVert 3) × ℕ) := bl 0 (dMG j₁)

theorem ord_S₁ : Ord S₁ := ord_bl _ _

theorem S₂_sub (j₁ : Fin 3) : S₂ j₁ ⊆ S₁ := bl_mono le_rfl (dMG_le_one j₁)

theorem S₁_eq (j₁ : Fin 3) : S₁ = S₂ j₁ ∪ bl (dMG j₁) oneMG :=
  (bl_union (lo := (0 : MG 3)) (fun _ => Nat.zero_le _) (dMG_le_one j₁)).symm

theorem S₂_disjoint (j₁ : Fin 3) : Disjoint (S₂ j₁) (bl (dMG j₁) oneMG) := bl_disjoint

theorem mult_zero_sub (I : MG 3) : (mult (bl 0 I)).val = I.val := by
  funext v u
  rw [val_mult_bl]
  congr 1

theorem divisible_S₁ : (mult S₁).Divisible := divisible_mult_bl oneMG_divisible

theorem divisible_S₂ (j₁ : Fin 3) : (mult (S₂ j₁)).Divisible := divisible_mult_bl (dMG_divisible j₁)

theorem divisible_S₁₂ (j₁ : Fin 3) : (mult (bl (dMG j₁) oneMG)).Divisible := by
  intro v j j' hj hj'
  have h : ∀ j, (mult (bl (dMG j₁) oneMG)).deg v j = (oneMG - dMG j₁).deg v j := fun j => by
    unfold MG.deg
    exact sum_congr rfl fun i _ => by rw [val_mult_bl]
  rw [h, h]
  exact (oneMG_divisible.sub (dMG_divisible j₁) (dMG_le_one j₁)) v j j' hj hj'

/-- The roots of `θ(D)`: `w¹_{j₁}` is the number `j₁` and `w²_{j₁}` the number `3 + j₁`. -/
theorem kv_root₀ (j₁ : Fin 3) : kv ((0, j₁) : KVert 3) = j₁.val := by simp [kv]

theorem kv_root₁ (j₁ : Fin 3) : kv ((1, j₁) : KVert 3) = 3 + j₁.val := by simp [kv]

/-- The data of one degree transfer gadget. -/
structure DSpec (W : Type*) where
  /-- The part of the roots. -/
  a : ℕ
  /-- The other part. -/
  b : ℕ
  /-- The class of the roots. -/
  j₁ : Fin 3
  /-- The root losing a neighbour of class `j₁ + 1`. -/
  x : W
  /-- The root gaining one. -/
  y : W

/-- The size bound of `θ(D)`. -/
def BD : ℕ := 3 * 3 + 8 * (9 * 3 ^ 2 * 1)

theorem card_supp_S₁ : #(supp (Th S₁)) ≤ BD :=
  (card_supp_Th _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 8 (card_bl_le (k := 3) 1)) _)

/-- The labels of the relabelled gadget. -/
noncomputable def cellD (part : W → Fin 3) (P : ℕ → Finset W) (d : DSpec W) (v : ℕ) : Finset W :=
  (glab (k := 3) ((tau d.j₁).symm v)).elim ∅ (cell part (Pab P d.a d.b))

/-- **Lemma 5.2 for `θ(D)`**: edge-disjoint copies of `θ(D_{x,y})` with prescribed roots. -/
theorem exists_D_copies (G : SimpleGraph W) [DecidableRel G.Adj] (part : W → Fin 3)
    (P : ℕ → Finset W) {S : Finset ((KVert 3 × KVert 3) × ℕ)} (hS : Ok S)
    (hSB : #(supp (Th S)) ≤ BD) {m θ ρ σ c₀ : ℕ} (hθ : 0 < θ) (d : ℕ → DSpec W)
    (hxy : ∀ i < m, (d i).x ≠ (d i).y)
    (hxd : ∀ i < m, (d i).x ∈ cls part (P (d i).a) (d i).j₁)
    (hyd : ∀ i < m, (d i).y ∈ cls part (P (d i).a) (d i).j₁)
    (hρ : ∀ w, #((range m).filter fun i => w = (d i).x ∨ w = (d i).y) ≤ ρ)
    (hσ : ∀ i < m, ∀ x (c : ℕ) (j : Fin 3), (c = (d i).a ∨ c = (d i).b) → part x ≠ j →
      #((cls part (P c) j).filter fun w => ¬ G.Adj x w) ≤ σ)
    (hc₀ : ∀ i < m, ∀ (c : ℕ) (j : Fin 3), (c = (d i).a ∨ c = (d i).b) → c₀ ≤ #(cls part (P c) j))
    (hroom : 2 * (θ + BD + ρ * BD) + 2 * m * BD ^ 2 / θ + BD < c₀ - 2 * (σ + 1)) :
    ∃ f : ℕ → ℕ → W, (∀ i < m, IsEmb part (Pab P (d i).a (d i).b) S (f i)) ∧
      (∀ i < m, f i (d i).j₁.val = (d i).x ∧ f i (3 + (d i).j₁.val) = (d i).y) ∧
      (∀ i < m, (Th S).image (Sym2.map (f i)) ⊆ G.edgeFinset) ∧
      (∀ i < m, ∀ i' < m, i ≠ i' → Disjoint ((Th S).image (Sym2.map (f i)))
        ((Th S).image (Sym2.map (f i')))) ∧
      ∀ w, edeg ((range m).biUnion fun i => (Th S).image (Sym2.map (f i))) w ≤
        θ + BD + ρ * BD := by
  classical
  let g : ℕ → Gadget W := fun i =>
    ⟨gD (d i).j₁ S, 2, fun u => if u = 0 then (d i).x else (d i).y, cellD part P (d i)⟩
  -- the vertices of the relabelled gadget below `2` are the roots
  have hroot : ∀ x, rootCount g m x ≤ ρ := by
    intro x
    refine (card_le_card fun i hi => ?_).trans (hρ x)
    obtain ⟨hi, hx⟩ := mem_filter.1 hi
    refine mem_filter.2 ⟨hi, ?_⟩
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hx
    obtain ⟨-, hu2⟩ := mem_filter.1 hu
    show (if u = 0 then (d i).x else (d i).y) = (d i).x ∨
      (if u = 0 then (d i).x else (d i).y) = (d i).y
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  -- the labels of the free vertices
  have hL : ∀ i, ∀ v ∈ supp (gD (d i).j₁ S), 2 ≤ v →
      ∃ u : KVert 3, glab (k := 3) ((tau (d i).j₁).symm v) = some u ∧
        cellD part P (d i) v = cell part (Pab P (d i).a (d i).b) u := by
    intro i v hv _
    rw [supp_gD] at hv
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hv
    obtain ⟨u, hu⟩ := glab_some hz
    refine ⟨u, by rw [Equiv.symm_apply_apply]; exact hu, ?_⟩
    simp [cellD, hu]
  obtain ⟨f', hemb, hdisj, hdeg⟩ := exists_many_embeddings (augG G part) (d := 2) (B := BD)
    (ρ := ρ) (m := m) hθ g (fun i _ => natDegen_gD hS) (fun i _ => loopless_gD _ hS)
    (fun i _ => touches_gD _) (fun i hi u _ v _ hu hv h => by
      simp only [g] at h
      interval_cases u <;> interval_cases v <;> simp_all [Ne.symm])
    (fun i _ => (card_supp_gD _ _).trans hSB) hroot (by
      intro i hi v hv hv2 S hS
      obtain ⟨u, hu, hLu⟩ := hL i v hv hv2
      show _ < #(commonNbrs (augG G part) S ∩ cellD part P (d i) v)
      rw [hLu]
      have hcell : ∃ c, (c = (d i).a ∨ c = (d i).b) ∧
          cell part (Pab P (d i).a (d i).b) u = cls part (P c) u.2 := by
        by_cases h2 : (u.1 : ℕ) = 2
        · exact ⟨(d i).b, Or.inr rfl, by simp only [cell, Pab, if_pos h2]⟩
        · exact ⟨(d i).a, Or.inl rfl, by simp only [cell, Pab, if_neg h2]⟩
      obtain ⟨c, hc, hce⟩ := hcell
      rw [hce]
      have hT : ∀ w ∈ cls part (P c) u.2, part w = u.2 := fun w hw => part_of_mem_cls hw
      have h1 := card_common_aug_cell G part hT (fun x hx => hσ i hi x c u.2 hc hx) S
      have h2 := hc₀ i hi c u.2 hc
      have h3 : #S * (σ + 1) ≤ 2 * (σ + 1) := Nat.mul_le_mul_right _ hS
      omega)
  -- undo the relabelling
  have himg : ∀ i, (Th S).image (Sym2.map (f' i ∘ tau (d i).j₁)) =
      (gD (d i).j₁ S).image (Sym2.map (f' i)) := by
    intro i
    rw [gD, image_image]
    congr 1
    funext e
    simp [Function.comp, Sym2.map_map]
  have hEmb : ∀ i < m, IsEmb part (Pab P (d i).a (d i).b) S (f' i ∘ tau (d i).j₁) := by
    intro i hi
    refine ⟨fun x hx y hy h => ?_, fun x hx v hv => ?_⟩
    · have hx' : tau (d i).j₁ x ∈ supp (gD (d i).j₁ S) := by
        rw [supp_gD]; exact mem_image_of_mem _ hx
      have hy' : tau (d i).j₁ y ∈ supp (gD (d i).j₁ S) := by
        rw [supp_gD]; exact mem_image_of_mem _ hy
      exact (tau (d i).j₁).injective ((hemb i hi).2.2.1 _ hx' _ hy' h)
    · have hx' : tau (d i).j₁ x ∈ supp (gD (d i).j₁ S) := by
        rw [supp_gD]; exact mem_image_of_mem _ hx
      by_cases h2 : 2 ≤ tau (d i).j₁ x
      · have := (hemb i hi).2.1 _ hx' h2
        simp only [g, cellD, Equiv.symm_apply_apply, hv, Option.elim] at this
        exact this
      · push Not at h2
        have hf₀ := (hemb i hi).1 _ h2
        simp only [Function.comp_apply, hf₀, g]
        rcases tau_lt_two _ h2 with hx0 | hx1
        · have hv' : v = (0, (d i).j₁) := by
            rw [hx0, ← kv_root₀, glab_kv] at hv
            exact (Option.some_injective _ hv).symm
          rw [hx0, tau_root₀, if_pos rfl, hv']
          exact hxd i hi
        · have hv' : v = (1, (d i).j₁) := by
            rw [hx1, ← kv_root₁, glab_kv] at hv
            exact (Option.some_injective _ hv).symm
          rw [hx1, tau_root₁, if_neg one_ne_zero, hv']
          exact hyd i hi
  refine ⟨fun i => f' i ∘ tau (d i).j₁, hEmb, fun i hi => ⟨?_, ?_⟩, fun i hi => ?_,
    fun i hi i' hi' hne => ?_, fun w => ?_⟩
  · show f' i (tau (d i).j₁ (d i).j₁.val) = (d i).x
    rw [tau_root₀, (hemb i hi).1 0 (by norm_num)]
    simp [g]
  · show f' i (tau (d i).j₁ (3 + (d i).j₁.val)) = (d i).y
    rw [tau_root₁, (hemb i hi).1 1 (by norm_num)]
    simp [g]
  · -- inside `G`
    intro e he
    obtain ⟨e', he', rfl⟩ := mem_image.1 he
    induction e' using Sym2.ind with
    | _ a b =>
      obtain ⟨va, vb, ha, hb, hne⟩ := cross_Th hS he'
      have hsa : a ∈ supp (Th S) := mem_supp.2 ⟨_, he', Sym2.mem_mk_left _ _⟩
      have hsb : b ∈ supp (Th S) := mem_supp.2 ⟨_, he', Sym2.mem_mk_right _ _⟩
      have hfa := (hEmb i hi).lab a hsa va ha
      have hfb := (hEmb i hi).lab b hsb vb hb
      have hτ : Sym2.map (tau (d i).j₁) s(a, b) ∈ gD (d i).j₁ S := mem_image_of_mem _ he'
      have hadj := (hemb i hi).2.2.2 _ hτ
      simp only [Sym2.map_mk, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hadj ⊢
      rcases hadj with h | ⟨-, h⟩
      · exact h
      · exact absurd ((part_of_mem_cls hfa).symm.trans (h.trans (part_of_mem_cls hfb))) hne
  · show Disjoint ((Th S).image (Sym2.map (f' i ∘ tau (d i).j₁)))
      ((Th S).image (Sym2.map (f' i' ∘ tau (d i').j₁)))
    rw [himg, himg]
    exact hdisj i hi i' hi' hne
  · have : ((range m).biUnion fun i => (Th S).image (Sym2.map (f' i ∘ tau (d i).j₁))) =
        usedEdges g f' m := by
      unfold usedEdges
      exact biUnion_congr rfl fun i _ => himg i
    show edeg ((range m).biUnion fun i => (Th S).image (Sym2.map (f' i ∘ tau (d i).j₁))) w ≤ _
    rw [this]
    exact hdeg w

end Theta

end BKLOT
