/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.ThetaTmpl
public import BKLOT.Multigraph
public import BKLOT.Embedding
public import Mathlib.Data.Nat.Pairing

/-!
# The gadget `θ(K(N))` on `ℕ` (Section 10.1 of BKLOT, for triangles)

The vertex `w^i_j` of `K₃(k)` is the number `kv (i, j) = 3i + j < 3k`. A *block* is a pair `(e, c)`
of an edge `e` of `K₃(k)` (a pair of vertices in different classes) and a copy number `c`; its
private vertices are `base e c + u` for the local copy vertices `2 ≤ u < 8`, and its edges are the
image of the template `θ(e)` under `loc e c`. For a set `S` of blocks, `Th S` is the union of their
edges; `θ(K(N))` is `Th` of all blocks with `c < N`, and `θ(I)` for a multigraph `I ≤ N` is `Th` of
the blocks with `c < I e`.

Since the private vertices of different blocks are distinct, every edge belongs to a single block;
the vertices of `K₃(k)` come first and are independent, and every private vertex has at most two
neighbours, so `Th S` has back-degeneracy `2` ((10.3)).
-/

@[expose] public section

open Finset

namespace BKLOT

namespace Theta

variable {k : ℕ}

/-- The number of the vertex `w^i_j`. -/
def kv (v : KVert k) : ℕ := 3 * v.1.val + v.2.val

theorem kv_lt (v : KVert k) : kv v < 3 * k := by
  have := v.1.isLt; have := v.2.isLt; unfold kv; omega

theorem kv_inj {v w : KVert k} (h : kv v = kv w) : v = w := by
  have := v.2.isLt; have := w.2.isLt
  unfold kv at h
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- The first private vertex number of a block (minus `2`). -/
def base (e : KVert k × KVert k) (c : ℕ) : ℕ :=
  3 * k + 8 * Nat.pair (Nat.pair (kv e.1) (kv e.2)) c

theorem base_ge (e : KVert k × KVert k) (c : ℕ) : 3 * k ≤ base e c := by unfold base; omega

theorem base_inj {e e' : KVert k × KVert k} {c c' u u' : ℕ} (hu : u < 8) (hu' : u' < 8)
    (h : base e c + u = base e' c' + u') : e = e' ∧ c = c' ∧ u = u' := by
  unfold base at h
  have h1 : Nat.pair (Nat.pair (kv e.1) (kv e.2)) c =
      Nat.pair (Nat.pair (kv e'.1) (kv e'.2)) c' := by omega
  have h2 : u = u' := by omega
  rw [Nat.pair_eq_pair, Nat.pair_eq_pair] at h1
  exact ⟨Prod.ext (kv_inj h1.1.1) (kv_inj h1.1.2), h1.2, h2⟩

/-- Whether the edge lies inside one part. -/
def same (e : KVert k × KVert k) : Bool := decide (e.1.1 = e.2.1)

/-- The global number of a local vertex of the block `(e, c)`. -/
def loc (e : KVert k × KVert k) (c : ℕ) (u : Fin 8) : ℕ :=
  if u = 0 then kv e.1 else if u = 1 then kv e.2 else base e c + u.val

theorem loc_cases (e : KVert k × KVert k) (c : ℕ) (u : Fin 8) :
    (u = 0 ∧ loc e c u = kv e.1) ∨ (u = 1 ∧ loc e c u = kv e.2) ∨
      (2 ≤ u.val ∧ loc e c u = base e c + u.val) := by
  unfold loc
  split_ifs with h0 h1
  · exact Or.inl ⟨h0, rfl⟩
  · exact Or.inr (Or.inl ⟨h1, rfl⟩)
  · refine Or.inr (Or.inr ⟨?_, rfl⟩)
    rcases u with ⟨u, hu⟩
    simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one] at h0 h1
    simp only
    omega

theorem loc_zero (e : KVert k × KVert k) (c : ℕ) : loc e c 0 = kv e.1 := by simp [loc]

theorem loc_one (e : KVert k × KVert k) (c : ℕ) : loc e c 1 = kv e.2 := by simp [loc]

theorem loc_big {e : KVert k × KVert k} {c : ℕ} {u : Fin 8} (hu : 2 ≤ u.val) :
    loc e c u = base e c + u.val := by
  rcases loc_cases e c u with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, h⟩
  · simp at hu
  · simp at hu
  · exact h

/-- A local vertex is either a vertex of `K₃(k)` or a private vertex. -/
theorem loc_small_or (e : KVert k × KVert k) (c : ℕ) (u : Fin 8) :
    (u.val < 2 ∧ loc e c u < 3 * k) ∨ (2 ≤ u.val ∧ loc e c u = base e c + u.val) := by
  rcases loc_cases e c u with ⟨rfl, h⟩ | ⟨rfl, h⟩ | h
  · exact Or.inl ⟨by simp, h ▸ kv_lt _⟩
  · exact Or.inl ⟨by simp, h ▸ kv_lt _⟩
  · exact Or.inr h

theorem loc_inj {e : KVert k × KVert k} {c : ℕ} (he : e.1.2 ≠ e.2.2) {a b : Fin 8}
    (h : loc e c a = loc e c b) : a = b := by
  have hb := base_ge e c
  rcases loc_cases e c a with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨ha2, ha⟩ <;>
    rcases loc_cases e c b with ⟨rfl, hb'⟩ | ⟨rfl, hb'⟩ | ⟨hb2, hb'⟩
  · rfl
  · exact absurd (congrArg Prod.snd (kv_inj (ha ▸ hb' ▸ h))) he
  · have := kv_lt e.1; omega
  · exact absurd (congrArg Prod.snd (kv_inj (ha ▸ hb' ▸ h))).symm he
  · rfl
  · have := kv_lt e.2; omega
  · have := kv_lt e.1; omega
  · have := kv_lt e.2; omega
  · exact Fin.ext (base_inj a.isLt b.isLt (ha ▸ hb' ▸ h)).2.2

/-- The edges of the block `(e, c)`. -/
def blk (e : KVert k × KVert k) (c : ℕ) : Finset (Sym2 ℕ) :=
  (Theta.tmpl (same e) e.1.2 e.2.2).image (Sym2.map (loc e c))

/-- The union of the blocks of `S`. -/
def Th (S : Finset ((KVert k × KVert k) × ℕ)) : Finset (Sym2 ℕ) := S.biUnion fun p => blk p.1 p.2

/-- The blocks of `S` come from edges of `K₃(k)`. -/
def Ok (S : Finset ((KVert k × KVert k) × ℕ)) : Prop := ∀ p ∈ S, p.1.1.2 ≠ p.1.2.2

theorem mem_blk {e : KVert k × KVert k} {c : ℕ} {z : Sym2 ℕ} :
    z ∈ blk e c ↔ ∃ a b, s(a, b) ∈ tmpl (same e) e.1.2 e.2.2 ∧ z = s(loc e c a, loc e c b) := by
  simp only [blk, mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    induction w using Sym2.ind with
    | _ a b => exact ⟨a, b, hw, Sym2.map_mk _ _ _⟩
  · rintro ⟨a, b, h, rfl⟩
    exact ⟨_, h, Sym2.map_mk _ _ _⟩

theorem mk_mem_Th {S : Finset ((KVert k × KVert k) × ℕ)} {p : (KVert k × KVert k) × ℕ}
    (hp : p ∈ S) {a b : Fin 8} (h : s(a, b) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2) :
    s(loc p.1 p.2 a, loc p.1 p.2 b) ∈ Th S :=
  mem_biUnion.2 ⟨p, hp, mem_blk.2 ⟨a, b, h, rfl⟩⟩

/-- An edge at a private vertex lies in its block. -/
theorem edge_block {S : Finset ((KVert k × KVert k) × ℕ)} {x : ℕ} {e : KVert k × KVert k}
    {c : ℕ} {u : Fin 8} (hu : 2 ≤ u.val) (h : s(x, base e c + u.val) ∈ Th S) :
    (e, c) ∈ S ∧ ∃ u', s(u, u') ∈ tmpl (same e) e.1.2 e.2.2 ∧ x = loc e c u' := by
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 h
  obtain ⟨a, b, hab, hz⟩ := mem_blk.1 hz
  have key : ∀ a' b' : Fin 8, s(a', b') ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 →
      base e c + u.val = loc p.1 p.2 a' → x = loc p.1 p.2 b' →
      (e, c) ∈ S ∧ ∃ u', s(u, u') ∈ tmpl (same e) e.1.2 e.2.2 ∧ x = loc e c u' := by
    intro a' b' hab' h1 h2
    rcases loc_small_or p.1 p.2 a' with ⟨-, ha⟩ | ⟨-, ha⟩
    · have := base_ge e c; omega
    · rw [ha] at h1
      obtain ⟨he, hc, hu'⟩ := base_inj u.isLt a'.isLt h1
      have hp' : p = (e, c) := Prod.ext he.symm hc.symm
      subst hp'
      have : u = a' := Fin.ext hu'
      subst this
      exact ⟨hp, b', hab', h2⟩
  rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key b a (by rwa [Sym2.eq_swap]) h2 h1
  · exact key a b hab h2 h1

/-- An edge at a vertex of `K₃(k)` joins it to the copy of the other endpoint in a block. -/
theorem edge_kv {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ok S) {w : KVert k} {x : ℕ}
    (h : s(kv w, x) ∈ Th S) :
    ∃ p ∈ S, (p.1.1 = w ∧ x = loc p.1 p.2 (cpy (same p.1) 1 p.1.2.2)) ∨
      (p.1.2 = w ∧ x = loc p.1 p.2 (cpy (same p.1) 0 p.1.1.2)) := by
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 h
  obtain ⟨a, b, hab, hz⟩ := mem_blk.1 hz
  have key : ∀ a' b' : Fin 8, s(a', b') ∈ tmpl (same p.1) p.1.1.2 p.1.2.2 →
      kv w = loc p.1 p.2 a' → x = loc p.1 p.2 b' →
      ∃ p ∈ S, (p.1.1 = w ∧ x = loc p.1 p.2 (cpy (same p.1) 1 p.1.2.2)) ∨
        (p.1.2 = w ∧ x = loc p.1 p.2 (cpy (same p.1) 0 p.1.1.2)) := by
    intro a' b' hab' h1 h2
    rcases loc_cases p.1 p.2 a' with ⟨rfl, ha⟩ | ⟨rfl, ha⟩ | ⟨-, ha⟩
    · have hw : p.1.1 = w := (kv_inj (ha ▸ h1)).symm
      have hb' := (tmpl_nbr0 _ _ _ (hS p hp) b').1 hab'
      exact ⟨p, hp, Or.inl ⟨hw, hb' ▸ h2⟩⟩
    · have hw : p.1.2 = w := (kv_inj (ha ▸ h1)).symm
      have hb' := (tmpl_nbr1 _ _ _ (hS p hp) b').1 hab'
      exact ⟨p, hp, Or.inr ⟨hw, hb' ▸ h2⟩⟩
    · have := kv_lt w; have := base_ge p.1 p.2; omega
  rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key a b hab h1 h2
  · exact key b a (by rwa [Sym2.eq_swap]) h1 h2

theorem loopless_Th {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ok S) :
    ∀ z ∈ Th S, ¬ z.IsDiag := by
  intro z hz
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hz
  obtain ⟨a, b, hab, rfl⟩ := mem_blk.1 hz
  rw [Sym2.mk_isDiag_iff]
  intro h
  exact tmpl_loopless _ _ _ (hS p hp) a b hab (loc_inj (hS p hp) h)

theorem touches_Th (S : Finset ((KVert k × KVert k) × ℕ)) : Touches 0 (Th S) :=
  fun z _ => ⟨z.out.1, Sym2.out_fst_mem z, Nat.zero_le _⟩

/-- **(10.3)**: `θ` has back-degeneracy `2`. -/
theorem natDegen_Th {S : Finset ((KVert k × KVert k) × ℕ)} (hS : Ok S) : NatDegen 2 (Th S) := by
  intro v
  by_cases h : ∃ p ∈ S, ∃ a : Fin 8, 2 ≤ a.val ∧ v = base p.1 p.2 + a.val
  · obtain ⟨p, hp, a, ha, rfl⟩ := h
    calc #(backNbrs (Th S) (base p.1 p.2 + a.val))
        ≤ #((univ.filter fun b => s(a, b) ∈ tmpl (same p.1) p.1.1.2 p.1.2.2).image
            (loc p.1 p.2)) := by
          refine card_le_card fun u hu => ?_
          obtain ⟨-, hu⟩ := mem_backNbrs.1 hu
          obtain ⟨-, u', hu', rfl⟩ := edge_block ha hu
          exact mem_image.2 ⟨u', mem_filter.2 ⟨mem_univ _, hu'⟩, rfl⟩
      _ ≤ _ := card_image_le
      _ ≤ 2 := tmpl_deg_le _ _ _ (hS p hp) a ha
  · push Not at h
    have hemp : backNbrs (Th S) v = ∅ := by
      refine eq_empty_of_forall_notMem fun u hu => ?_
      obtain ⟨huv, hu⟩ := mem_backNbrs.1 hu
      obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hu
      obtain ⟨a, b, hab, hz⟩ := mem_blk.1 hz
      have hbig := tmpl_big _ _ _ a b hab
      have hgt := base_ge p.1 p.2
      -- the vertex `v` is not private, so the other endpoint is, and it is larger than `v`
      have key : ∀ a' b' : Fin 8, (2 ≤ a'.val ∨ 2 ≤ b'.val) → u = loc p.1 p.2 a' →
          v = loc p.1 p.2 b' → False := by
        intro a' b' hab' h1 h2
        rcases loc_small_or p.1 p.2 b' with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩
        · rcases loc_small_or p.1 p.2 a' with ⟨ha1, -⟩ | ⟨-, ha2⟩
          · omega
          · omega
        · exact h p hp b' hb1 (h2.trans hb2)
      rcases Sym2.eq_iff.1 hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact key a b hbig h1 h2
      · exact key b a hbig.symm h1 h2
    rw [hemp]
    simp

theorem supp_Th_subset (S : Finset ((KVert k × KVert k) × ℕ)) :
    supp (Th S) ⊆ (univ : Finset (KVert k)).image kv ∪
      S.biUnion fun p => (univ : Finset (Fin 8)).image fun u => base p.1 p.2 + u.val := by
  intro v hv
  obtain ⟨z, hz, hvz⟩ := mem_supp.1 hv
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hz
  obtain ⟨a, b, -, rfl⟩ := mem_blk.1 hz
  have hloc : ∀ u : Fin 8, loc p.1 p.2 u ∈ (univ : Finset (KVert k)).image kv ∪
      S.biUnion fun p => (univ : Finset (Fin 8)).image fun u => base p.1 p.2 + u.val := by
    intro u
    rcases loc_cases p.1 p.2 u with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩
    · exact mem_union_left _ (mem_image.2 ⟨_, mem_univ _, h.symm⟩)
    · exact mem_union_left _ (mem_image.2 ⟨_, mem_univ _, h.symm⟩)
    · exact mem_union_right _ (mem_biUnion.2 ⟨p, hp, mem_image.2 ⟨u, mem_univ _, h.symm⟩⟩)
  rcases Sym2.mem_iff.1 hvz with rfl | rfl
  · exact hloc a
  · exact hloc b

theorem card_supp_Th (S : Finset ((KVert k × KVert k) × ℕ)) :
    #(supp (Th S)) ≤ 3 * k + 8 * #S := by
  refine (card_le_card (supp_Th_subset S)).trans ((card_union_le _ _).trans ?_)
  refine Nat.add_le_add ?_ ?_
  · refine card_image_le.trans ?_
    simp [Fintype.card_prod, Nat.mul_comm]
  · refine card_biUnion_le.trans ?_
    calc ∑ p ∈ S, #((univ : Finset (Fin 8)).image fun u => base p.1 p.2 + u.val)
        ≤ ∑ _p ∈ S, 8 := sum_le_sum fun p _ => card_image_le.trans (by simp)
      _ = 8 * #S := by rw [sum_const, smul_eq_mul, Nat.mul_comm]

/-- Every edge of `Th S` has a private vertex. -/
theorem exists_private {S : Finset ((KVert k × KVert k) × ℕ)} {z : Sym2 ℕ} (hz : z ∈ Th S) :
    ∃ p ∈ S, ∃ a : Fin 8, 2 ≤ a.val ∧ ∃ x, z = s(x, base p.1 p.2 + a.val) := by
  obtain ⟨p, hp, hz⟩ := mem_biUnion.1 hz
  obtain ⟨a, b, hab, rfl⟩ := mem_blk.1 hz
  rcases tmpl_big _ _ _ a b hab with ha | hb
  · exact ⟨p, hp, a, ha, loc p.1 p.2 b, by rw [loc_big ha, Sym2.eq_swap]⟩
  · exact ⟨p, hp, b, hb, loc p.1 p.2 a, by rw [loc_big hb]⟩

theorem Th_disjoint {S S' : Finset ((KVert k × KVert k) × ℕ)} (h : Disjoint S S') :
    Disjoint (Th S) (Th S') := by
  refine disjoint_left.2 fun z hz hz' => ?_
  obtain ⟨p, hp, a, ha, x, rfl⟩ := exists_private hz
  exact disjoint_left.1 h hp (edge_block ha hz').1

theorem Th_union (S S' : Finset ((KVert k × KVert k) × ℕ)) : Th (S ∪ S') = Th S ∪ Th S' :=
  union_biUnion

theorem Th_mono {S S' : Finset ((KVert k × KVert k) × ℕ)} (h : S ⊆ S') : Th S ⊆ Th S' :=
  biUnion_subset_biUnion_of_subset_left _ h

/-! ### Labels -/

/-- The label (cell) of a local vertex of a block. -/
def blab (e : KVert k × KVert k) (u : Fin 8) : KVert k :=
  (if side (same e) u = 0 then e.1.1 else e.2.1, tcl e.1.2 e.2.2 u)

theorem blab_zero (e : KVert k × KVert k) : blab e 0 = e.1 := by
  simp [blab, side_zero, tcl_zero]

theorem blab_one (e : KVert k × KVert k) : blab e 1 = e.2 := by
  unfold blab
  rw [side_one, tcl_one]
  by_cases h : same e = true
  · have : e.1.1 = e.2.1 := of_decide_eq_true h
    simp [h, this]
  · simp [h]

open Classical in
/-- The label of a vertex of `θ`. -/
noncomputable def glab (x : ℕ) : Option (KVert k) :=
  if h : ∃ v : KVert k, kv v = x then some h.choose
  else if h : ∃ q : ((KVert k × KVert k) × ℕ) × Fin 8, 2 ≤ q.2.val ∧ base q.1.1 q.1.2 + q.2.val = x
    then some (blab h.choose.1.1 h.choose.2) else none

theorem glab_kv (v : KVert k) : glab (k := k) (kv v) = some v := by
  have h : ∃ w : KVert k, kv w = kv v := ⟨v, rfl⟩
  rw [glab, dif_pos h, kv_inj h.choose_spec]

theorem glab_base (e : KVert k × KVert k) (c : ℕ) {u : Fin 8} (hu : 2 ≤ u.val) :
    glab (k := k) (base e c + u.val) = some (blab e u) := by
  have h1 : ¬ ∃ w : KVert k, kv w = base e c + u.val := by
    rintro ⟨w, hw⟩
    have := kv_lt w; have := base_ge e c; omega
  have h2 : ∃ q : ((KVert k × KVert k) × ℕ) × Fin 8, 2 ≤ q.2.val ∧
      base q.1.1 q.1.2 + q.2.val = base e c + u.val := ⟨((e, c), u), hu, rfl⟩
  rw [glab, dif_neg h1, dif_pos h2]
  obtain ⟨-, hq⟩ := h2.choose_spec
  obtain ⟨he, -, hu'⟩ := base_inj h2.choose.2.isLt u.isLt hq
  rw [he, Fin.ext hu']

theorem glab_loc (e : KVert k × KVert k) (c : ℕ) (u : Fin 8) :
    glab (k := k) (loc e c u) = some (blab e u) := by
  rcases loc_cases e c u with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨hu, h⟩
  · rw [h, glab_kv, blab_zero]
  · rw [h, glab_kv, blab_one]
  · rw [h, glab_base e c hu]

end Theta

end BKLOT
