/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import BKLOT.Lemma111
public import BKLOT.Restrict

/-!
# Lemma 11.1 inside a part

`BKLOT.lemma111` is stated for a partition of the whole vertex type. Here it is applied inside a
set `S` of vertices, partitioned into `C 0, …, C (k-1)`, by passing to the subtype `↥S`.
-/

@[expose] public section

open Finset

namespace BKLOT

variable {W : Type*} [Fintype W] [DecidableEq W] {S : Finset W}

theorem liftV_cls (part : W → Fin 3) (T : Finset S) (j : Fin 3) :
    liftV S (cls (fun x : S => part x.1) T j) = cls part (liftV S T) j := by
  ext v
  simp only [mem_liftV, cls, mem_filter]
  constructor
  · rintro ⟨h, hT, hp⟩; exact ⟨⟨h, hT⟩, hp⟩
  · rintro ⟨⟨h, hT⟩, hp⟩; exact ⟨h, hT, hp⟩

theorem liftV_subtype {C : Finset W} (hC : C ⊆ S) :
    liftV S (C.subtype fun x => x ∈ S) = C := by
  ext v
  simp only [mem_liftV, mem_subtype]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨hC h, h⟩⟩

theorem liftV_univ : liftV S (univ : Finset S) = S := by
  ext v; simp [mem_liftV]

theorem liftV_nbIn (E : Finset (Sym2 W)) (x : S) (T : Finset S) :
    liftV S (nbIn (restr S E) x T) = nbIn E x.1 (liftV S T) := by
  ext z
  simp only [mem_liftV, mem_nbIn]
  constructor
  · rintro ⟨hz, hzT, he⟩; exact ⟨⟨hz, hzT⟩, (mem_restr (x := x) (y := ⟨z, hz⟩)).1 he⟩
  · rintro ⟨⟨hz, hzT⟩, he⟩; exact ⟨hz, hzT, (mem_restr (x := x) (y := ⟨z, hz⟩)).2 he⟩

theorem codeg_restr (E : Finset (Sym2 W)) (x y : S) (T : Finset S) :
    codeg (restr S E) x y T = codeg E x.1 y.1 (liftV S T) := by
  unfold codeg
  rw [← liftV_nbIn, ← liftV_nbIn, ← card_liftV (S := S) (nbIn (restr S E) x T ∩ _)]
  congr 1
  ext z
  simp only [mem_liftV, mem_inter]
  constructor
  · rintro ⟨hz, h1, h2⟩; exact ⟨⟨hz, h1⟩, ⟨hz, h2⟩⟩
  · rintro ⟨⟨hz, h1⟩, ⟨_, h2⟩⟩; exact ⟨hz, h1, h2⟩

theorem lift_crossK {C : ℕ → Finset W} {k : ℕ} (hC : ∀ i < k, C i ⊆ S) (E : Finset (Sym2 W)) :
    lift S (crossK (fun i => (C i).subtype fun x => x ∈ S) k (restr S E)) =
      crossK C k (insideE S E) := by
  ext e
  constructor
  · intro he
    obtain ⟨f, hf, rfl⟩ := mem_lift.1 he
    obtain ⟨hfE, hcr⟩ := mem_filter.1 hf
    refine mem_filter.2 ⟨?_, fun i hi hall => hcr i hi fun v hv => ?_⟩
    · rw [← lift_restr]; exact mem_lift.2 ⟨f, hfE, rfl⟩
    · rw [mem_subtype]
      exact hall v.1 (Sym2.mem_map.2 ⟨v, hv, rfl⟩)
  · intro he
    obtain ⟨heE, hcr⟩ := mem_filter.1 he
    rw [← lift_restr] at heE
    obtain ⟨f, hf, rfl⟩ := mem_lift.1 heE
    refine mem_lift.2 ⟨f, mem_filter.2 ⟨hf, fun i hi hall => hcr i hi fun w hw => ?_⟩, rfl⟩
    obtain ⟨v, hv, rfl⟩ := Sym2.mem_map.1 hw
    exact (mem_subtype).1 (hall v hv)

theorem insideE_eq_self {E : Finset (Sym2 W)} (hES : ∀ e ∈ E, ∀ v ∈ e, v ∈ S) : insideE S E = E :=
  filter_true_of_mem hES

/-- **Lemma 11.1 inside a part.** -/
theorem lemma111_on {δ : ℝ} (hfrac : FracThresholdLE δ) (hδ : 3 / 4 ≤ δ) {ε : ℝ} (hε : 0 < ε)
    (hε4 : ε ≤ 1 / 4) (hδε : δ + ε ≤ 1) {k : ℕ} (hk : 64 / ε ≤ k) {ρ : ℝ} (hρ0 : 0 < ρ)
    (hρ : ρ ≤ ε / (2 ^ 32 * k)) :
    ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ, ∀ (W : Type) [Fintype W] [DecidableEq W] (part : W → Fin 3)
      (S : Finset W) (C : ℕ → Finset W) (n : ℕ) (E G0 R : Finset (Sym2 W))
      (dx : W → ℕ → Fin 3 → ℝ),
      n₀ ≤ n → (∀ j, #(cls part S j) = n) → (∀ e ∈ E, ∀ v ∈ e, v ∈ S) →
      (∀ x y, s(x, y) ∈ E → part x ≠ part y) →
      (∀ v ∈ S, ∀ j j', j ≠ part v → j' ≠ part v → dg E v (cls part S j) = dg E v (cls part S j')) →
      (∀ v ∈ S, ∃ i < k, v ∈ C i) → (∀ i < k, C i ⊆ S) →
      (∀ i < k, ∀ i' < k, i ≠ i' → Disjoint (C i) (C i')) →
      (∀ i < k, ∀ j, n / k ≤ #(cls part (C i) j) ∧ #(cls part (C i) j) ≤ n / k + 1) →
      G0 ⊆ E \ crossK C k E → R ⊆ crossK C k E →
      (∀ x, ∀ i < k, ∀ j, dx x i j ≤ #(cls part (C i) j)) →
      (∀ i < k, ∀ x ∈ C i, ∀ j j', j ≠ part x → j' ≠ part x →
        (dg E x (cls part (C i) j) : ℝ) ≤ dg E x (cls part (C i) j') + α * n / k) →
      (∀ i < k, ∀ x ∈ S, ∀ (j : Fin 3), j ≠ part x →
        (δ + ε) * #(cls part (C i) j) ≤ dg (E \ G0) x (cls part (C i) j)) →
      (∀ i < k, ∀ x ∈ S, ∀ j, (dg R x (cls part (C i) j) : ℝ) ≤ ρ * dx x i j + α * n / k) →
      (∀ i < k, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ∀ j,
        (codeg R x y (cls part (C i) j) : ℝ) ≤ (ρ ^ 2 + α) * (n / k + 1)) →
      (∀ i < k, ∀ x ∈ S, x ∉ C i → ∀ j j', j ≠ part x → j' ≠ part x →
        (dg R x (cls part (C i) j) : ℝ) ≤ dg R x (cls part (C i) j') + 3 * α * n / k) →
      (∀ i < k, ∀ x ∈ S, ∀ y, x ∉ C i → y ∈ C i → ∀ j, j ≠ part x → j ≠ part y →
        ρ / 2 * dx x i j + ρ / 64 * #(cls part (C i) j) ≤
          dg (E \ G0) y (nbIn R x (cls part (C i) j))) →
      ∃ H ⊆ (E \ G0) \ crossK C k E, HasTriDecomp (crossK C k E ∪ H) ∧
        ∀ v, (edeg H v : ℝ) ≤ 9 * ρ * n := by
  obtain ⟨α, hα, n₀, h⟩ := lemma111 hfrac hδ hε hε4 hδε hk hρ0 hρ
  refine ⟨α, hα, n₀, fun W _ _ part S C n E G0 R dx hn hcls hES hE3 hEdiv hcov hCS hdisj hsize
    hG0 hR hdx ha hb hc hd he hf => ?_⟩
  classical
  set part' : S → Fin 3 := fun x => part x.1 with hpart'
  set P' : ℕ → Finset S := fun i => (C i).subtype fun x => x ∈ S with hP'
  have hliftP : ∀ i < k, liftV S (P' i) = C i := fun i hi => liftV_subtype (hCS i hi)
  have hcell : ∀ i < k, ∀ j, liftV S (cls part' (P' i) j) = cls part (C i) j := fun i hi j => by
    rw [liftV_cls, hliftP i hi]
  have hmemP : ∀ i < k, ∀ x : S, x ∈ P' i ↔ x.1 ∈ C i := fun i hi x => by
    simp only [hP', mem_subtype]
  have hEin : insideE S E = E := insideE_eq_self hES
  have hRE : R ⊆ E := hR.trans (crossK_subset _ _ _)
  have hcrossE : lift S (crossK P' k (restr S E)) = crossK C k E := by
    rw [lift_crossK hCS, hEin]
  obtain ⟨H', hH'sub, hH'dec, hH'deg⟩ := h S part' n (restr S E) (restr S G0) (restr S R) P'
    (fun x i j => dx x.1 i j) hn
    (fun j => by
      rw [← card_liftV, liftV_cls, liftV_univ]; exact hcls j)
    (fun x y hxy => hE3 x.1 y.1 (mem_restr.1 hxy))
    (fun v j j' hj hj' => by
      rw [dg_restr, dg_restr, liftV_cls, liftV_cls, liftV_univ]
      exact hEdiv v.1 v.2 j j' hj hj')
    (fun v => by
      obtain ⟨i, hi, hv⟩ := hcov v.1 v.2
      exact ⟨i, hi, (hmemP i hi v).2 hv⟩)
    (fun i hi i' hi' hii' => by
      refine disjoint_left.2 fun x h1 h2 => ?_
      exact disjoint_left.1 (hdisj i hi i' hi' hii') ((hmemP i hi x).1 h1) ((hmemP i' hi' x).1 h2))
    (fun i hi j => by rw [← card_liftV, hcell i hi j]; exact hsize i hi j)
    (by
      intro e he'
      have hm := (mem_restr'.1 he')
      obtain ⟨hE0, hX0⟩ := mem_sdiff.1 (hG0 hm)
      refine mem_sdiff.2 ⟨mem_restr'.2 hE0, fun hX => hX0 ?_⟩
      rw [← hcrossE]
      exact mem_lift.2 ⟨e, hX, rfl⟩)
    (by
      intro e he'
      have hm := hR (mem_restr'.1 he')
      rw [← hcrossE] at hm
      obtain ⟨f, hf, hfe⟩ := mem_lift.1 hm
      rwa [← sym2_map_val_injective hfe])
    (fun x i hi j => by rw [← card_liftV, hcell i hi j]; exact hdx x.1 i hi j)
    (fun i hi x hx j j' hj hj' => by
      rw [dg_restr, dg_restr, hcell i hi, hcell i hi]
      exact ha i hi x.1 ((hmemP i hi x).1 hx) j j' hj hj')
    (fun i hi x j hj => by
      rw [← restr_sdiff, dg_restr, hcell i hi, ← card_liftV, hcell i hi]
      exact hb i hi x.1 x.2 j hj)
    (fun i hi x j => by
      rw [dg_restr, hcell i hi]
      exact hc i hi x.1 x.2 j)
    (fun i hi x y hxy j => by
      rw [codeg_restr, hcell i hi]
      exact hd i hi x.1 x.2 y.1 y.2 (fun h => hxy (Subtype.ext h)) j)
    (fun i hi x hx j j' hj hj' => by
      rw [dg_restr, dg_restr, hcell i hi, hcell i hi]
      exact he i hi x.1 x.2 (fun h => hx ((hmemP i hi x).2 h)) j j' hj hj')
    (fun i hi x y hx hy j hjx hjy => by
      rw [← restr_sdiff, dg_restr, liftV_nbIn, hcell i hi, ← card_liftV, hcell i hi]
      exact hf i hi x.1 x.2 y.1 (fun h => hx ((hmemP i hi x).2 h)) ((hmemP i hi y).1 hy) j hjx hjy)
  refine ⟨lift S H', fun e he' => ?_, ?_, fun v => ?_⟩
  · obtain ⟨f, hf, rfl⟩ := mem_lift.1 he'
    obtain ⟨hf1, hf2⟩ := mem_sdiff.1 (hH'sub hf)
    rw [← restr_sdiff] at hf1
    refine mem_sdiff.2 ⟨mem_restr'.1 hf1, fun hX => hf2 ?_⟩
    rw [← hcrossE] at hX
    obtain ⟨g, hg, hge⟩ := mem_lift.1 hX
    rwa [← sym2_map_val_injective hge]
  · rw [← hcrossE, ← lift_union]
    exact hH'dec.lift
  · by_cases hv : v ∈ S
    · rw [show v = (⟨v, hv⟩ : S).1 from rfl, edeg_lift]
      exact hH'deg ⟨v, hv⟩
    · rw [edeg_lift_of_not_mem _ hv]
      push_cast
      have := hH'deg
      positivity

end BKLOT
