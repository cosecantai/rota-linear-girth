module
public import RotaSmallExcess.FrequencyTest
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Tactic.FinCases

/-! Convert the three incidence relations to an ordinary simple graph on
the disjoint sum of the active parts. Decode a clique decomposition back
into an array satisfying the three line-count conditions. -/

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

def SimpleThreshold (δ : ℝ) (N₀ : ℕ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (part : V → Fin 3) (n : ℕ),
    N₀ ≤ n → (∀ u v, G.Adj u v → part u ≠ part v) →
    (∀ v, num (fun u => G.Adj v u ∧ part u = part v + 1) =
      num (fun u => G.Adj v u ∧ part u = part v - 1)) →
    (∀ i, num (fun u => part u = i) = n) →
    (∀ v i, i ≠ part v → (1-δ)*n ≤ (num (fun u => G.Adj v u ∧ part u = i) : ℝ)) →
    ∃ D : Finset (Finset V), (∀ t ∈ D, G.IsNClique 3 t) ∧
      (∀ s ∈ D, ∀ t ∈ D, s ≠ t → (s ∩ t).card ≤ 1) ∧
      ∀ u v, G.Adj u v → ∃ t ∈ D, u ∈ t ∧ v ∈ t

namespace Adapter

variable {X Y Z V : Type} {a : X → Prop} {b : Y → Prop} {c : Z → Prop}
  {H : SimpleGraph V} {part : V → Fin 3} {D : Finset (Finset V)}

private theorem uniquePart (tri : ∀ u v, H.Adj u v → part u ≠ part v)
    {t : Finset V} (cl : H.IsNClique 3 t) (i : Fin 3) :
    ∃! v, v ∈ t ∧ part v = i := by
  let f (v : t) := part v
  have inj : Function.Injective f := by
    intro x y he
    by_contra ne
    exact tri x y (cl.isClique x.property y.property (fun h => ne (Subtype.ext h))) he
  have bij : Function.Bijective f := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj,by simp [cl.card_eq]⟩
  obtain ⟨v,hv⟩ := bij.2 i
  refine ⟨v.val,⟨v.property,hv⟩,?_⟩
  rintro u ⟨hu,h⟩
  exact congrArg Subtype.val (inj (show f ⟨u,hu⟩ = f v from h.trans hv.symm))

private theorem agree [DecidableEq V] {u v : V} {s t : Finset V}
    (sep : ∀ s ∈ D, ∀ t ∈ D, s ≠ t → (s ∩ t).card ≤ 1)
    (hs : s ∈ D) (ht : t ∈ D) (h : u ≠ v)
    (su : u ∈ s) (sv : v ∈ s) (tu : u ∈ t) (tv : v ∈ t) : s = t := by
  by_contra he
  exact h (card_le_one.mp (sep s hs t ht he) u (mem_inter.mpr ⟨su,tu⟩) v
    (mem_inter.mpr ⟨sv,tv⟩))

private def member (f : Subtype a → V) (t : Finset V) (x : X) :=
  ∃ hx : a x, f ⟨x,hx⟩ ∈ t

private theorem decodeLine [DecidableEq V] [Fintype Z]
    (tri : ∀ u v, H.Adj u v → part u ≠ part v)
    (cl : ∀ t ∈ D, H.IsNClique 3 t)
    (sep : ∀ s ∈ D, ∀ t ∈ D, s ≠ t → (s ∩ t).card ≤ 1)
    (cover : ∀ u v, H.Adj u v → ∃ t ∈ D, u ∈ t ∧ v ∈ t)
    (i : Fin 3) (f : Subtype a → V) (g : Subtype b → V) (h : Subtype c → V)
    (ne : ∀ x y, f x ≠ g y)
    (into : ∀ z, part (h z) = i)
    (onto : ∀ v, part v = i → ∃ z, h z = v) (inj : Function.Injective h)
    (x : X) (y : Y) (edge : Prop) (active : edge → a x ∧ b y)
    (adj : ∀ hx hy, H.Adj (f ⟨x,hx⟩) (g ⟨y,hy⟩) ↔ edge) :
    num (fun z => ∃ t ∈ D, member f t x ∧ member g t y ∧ member h t z) = bit edge := by
  by_cases e : edge
  · have hx := (active e).1
    have hy := (active e).2
    obtain ⟨t,ht,tx,ty⟩ := cover _ _ ((adj hx hy).2 e)
    have hu := uniquePart tri (cl t ht) i
    obtain ⟨v,hv,hi⟩ := hu.exists
    obtain ⟨z,rfl⟩ := onto v hi
    rw [show bit edge = 1 by simp [e]]
    refine num_of_unique (x := z.val) ⟨t,ht,⟨hx,tx⟩,⟨hy,ty⟩,z.property,hv⟩ ?_
    rintro w ⟨s,hs,⟨hx',sx⟩,⟨hy',sy⟩,hw,sw⟩
    have := agree sep hs ht (ne _ _) sx sy tx ty
    subst s
    exact congrArg Subtype.val (inj (hu.unique ⟨sw,into _⟩ ⟨hv,hi⟩))
  · rw [show bit edge = 0 by simp [e]]
    by_contra! hn
    obtain ⟨z,t,ht,⟨hx,tx⟩,⟨hy,ty⟩,_⟩ := num_pos.mp (Nat.pos_of_ne_zero hn)
    exact e ((adj hx hy).1 ((cl t ht).isClique tx ty (ne _ _)))

private abbrev Vert (a : X → Prop) (b : Y → Prop) (c : Z → Prop) :=
  Subtype a ⊕ Subtype b ⊕ Subtype c

private def side : Vert a b c → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

private def relation (G : Graph X Y Z) : Vert a b c → Vert a b c → Prop
  | .inl x, .inr (.inl y) | .inr (.inl y), .inl x => G.xy x y
  | .inl x, .inr (.inr z) | .inr (.inr z), .inl x => G.xz x z
  | .inr (.inl y), .inr (.inr z) | .inr (.inr z), .inr (.inl y) => G.yz y z
  | _, _ => False

private def simple (G : Graph X Y Z) (a : X → Prop) (b : Y → Prop) (c : Z → Prop) :
    SimpleGraph (Vert a b c) where
  Adj := relation G
  symm := ⟨by rintro (x|y|z) (x'|y'|z') h <;> exact h⟩
  loopless := ⟨by rintro (x|y|z) h <;> exact h⟩

private theorem proper (G : Graph X Y Z) (a : X → Prop) (b : Y → Prop) (c : Z → Prop) :
    ∀ u v, (simple G a b c).Adj u v → side u ≠ side v := by
  rintro (x|y|z) (x'|y'|z') h <;> try contradiction
  all_goals simp [side]

variable [Fintype X] [Fintype Y] [Fintype Z] {G : Graph X Y Z} {d : ℕ}

private theorem xy (h : Balanced G a b c d d d) (x : X) (y : Y) (he : G.xy x y) : a x ∧ b y := by
    exact ⟨Classical.byContradiction fun hx => (Nat.ne_of_gt (num_pos.mpr ⟨y,he⟩)) (h.x.off x hx),
      Classical.byContradiction fun hy => (Nat.ne_of_gt (num_pos.mpr ⟨x,he⟩)) (h.y.off y hy)⟩
private theorem xz (h : Balanced G a b c d d d) (x : X) (z : Z) (he : G.xz x z) : a x ∧ c z := by
    exact ⟨Classical.byContradiction fun hx => (Nat.ne_of_gt (num_pos.mpr ⟨z,he⟩)) ((h.x.eq x).symm.trans (h.x.off x hx)),
      Classical.byContradiction fun hz => (Nat.ne_of_gt (num_pos.mpr ⟨x,he⟩)) (h.z.off z hz)⟩
private theorem yz (h : Balanced G a b c d d d) (y : Y) (z : Z) (he : G.yz y z) : b y ∧ c z := by
    exact ⟨Classical.byContradiction fun hy => (Nat.ne_of_gt (num_pos.mpr ⟨z,he⟩)) ((h.y.eq y).symm.trans (h.y.off y hy)),
      Classical.byContradiction fun hz => (Nat.ne_of_gt (num_pos.mpr ⟨y,he⟩)) ((h.z.eq z).symm.trans (h.z.off z hz))⟩

private theorem decode (h : Balanced G a b c d d d)
    {D : Finset (Finset (Vert a b c))}
    (cl : ∀ t ∈ D, (simple G a b c).IsNClique 3 t)
    (sep : ∀ s ∈ D, ∀ t ∈ D, s ≠ t → (s ∩ t).card ≤ 1)
    (cover : ∀ u v, (simple G a b c).Adj u v → ∃ t ∈ D, u ∈ t ∧ v ∈ t) :
    Decomposes G := by
  let f (x : Subtype a) : Vert a b c := .inl x
  let g (y : Subtype b) : Vert a b c := .inr (.inl y)
  let k (z : Subtype c) : Vert a b c := .inr (.inr z)
  refine ⟨fun x y z => ∃ t ∈ D, member f t x ∧ member g t y ∧ member k t z,?_,?_,?_⟩
  · intro x y
    exact decodeLine (proper G a b c) cl sep cover 2 f g k
      (by intros; simp [f,g]) (fun _ => rfl)
      (by rintro (x|y|z) h <;> simp [side,k] at h ⊢)
      (by intro u v; simp [k]) x y (G.xy x y) (xy h x y) (fun _ _ => Iff.rfl)
  · intro x z
    refine Eq.trans (num_ext ?_) (decodeLine (proper G a b c) cl sep cover 1 f k g
      (by intros; simp [f,k]) (fun _ => rfl)
      (by rintro (x|y|z) h <;> simp [side,g] at h ⊢)
      (by intro u v; simp [g]) x z (G.xz x z) (xz h x z) (fun _ _ => Iff.rfl))
    intro y; simp only [and_comm]
  · intro y z
    refine Eq.trans (num_ext ?_) (decodeLine (proper G a b c) cl sep cover 0 g k f
      (by intros; simp [g,k]) (fun _ => rfl)
      (by rintro (x|y|z) h <;> simp [side,f] at h ⊢)
      (by intro u v; simp [f]) y z (G.yz y z) (yz h y z) (fun _ _ => Iff.rfl))
    intro x; simp only [and_comm, and_left_comm]

private theorem sumNum (P : Vert a b c → Prop) :
    num P = num (fun x => P (.inl x)) + (num (fun y => P (.inr (.inl y))) +
      num (fun z => P (.inr (.inr z)))) := by
  simp only [num_sum, Fintype.sum_sum_type]

private theorem actual (p q : X → Prop) (h : ∀ x, q x → p x) :
    num (fun x : Subtype p => q x.val) = num q := by
  rw [num_type]
  exact num_ext (fun x => ⟨And.right, fun hx => ⟨h x hx,hx⟩⟩)

private noncomputable def deg (G : Graph X Y Z) (v : Vert a b c) (i : Fin 3) : ℕ :=
  num fun u => (simple G a b c).Adj v u ∧ side u = i

private theorem counts (h : Balanced G a b c d d d) :
    (∀ x : Subtype a,
      deg G (Sum.inl x : Vert a b c) 1 = num (G.xy x) ∧
      deg G (Sum.inl x : Vert a b c) 2 = num (G.xz x)) ∧
    (∀ y : Subtype b,
      deg G (.inr (.inl y) : Vert a b c) 0 = num (fun x => G.xy x y) ∧
      deg G (.inr (.inl y) : Vert a b c) 2 = num (G.yz y)) ∧
    (∀ z : Subtype c,
      deg G (.inr (.inr z) : Vert a b c) 0 = num (fun x => G.xz x z) ∧
      deg G (.inr (.inr z) : Vert a b c) 1 = num (fun y => G.yz y z)) := by
  refine ⟨fun x => ⟨?_,?_⟩,fun y => ⟨?_,?_⟩,fun z => ⟨?_,?_⟩⟩
  all_goals unfold deg; rw [sumNum]; simp [side,simple,relation]
  · exact actual b (G.xy x) (fun y e => (xy h x y e).2)
  · exact actual c (G.xz x) (fun z e => (xz h x z e).2)
  · exact actual a (fun x => G.xy x y) (fun x e => (xy h x y e).1)
  · exact actual c (G.yz y) (fun z e => (yz h y z e).2)
  · exact actual a (fun x => G.xz x z) (fun x e => (xz h x z e).1)
  · exact actual b (fun y => G.yz y z) (fun y e => (yz h y z e).1)

private theorem degrees (h : Balanced G a b c d d d) (v : Vert a b c) :
    deg G v (side v + 1) = deg G v (side v - 1) ∧
      ∀ i, i ≠ side v → d ≤ deg G v i := by
  obtain ⟨cx,cy,cz⟩ := counts h
  rcases v with x | y | z
  · obtain ⟨p,q⟩ := cx x
    have u := h.x.low x x.property
    have v := u.trans_eq (h.x.eq x)
    refine ⟨p.trans ((h.x.eq x).trans q.symm),?_⟩
    intro i hi
    fin_cases i
    · exact False.elim (hi rfl)
    · exact u.trans_eq p.symm
    · exact v.trans_eq q.symm
  · obtain ⟨p,q⟩ := cy y
    have u := h.y.low y y.property
    have v := u.trans_eq (h.y.eq y)
    refine ⟨q.trans ((h.y.eq y).symm.trans p.symm),?_⟩
    intro i hi
    fin_cases i
    · exact u.trans_eq p.symm
    · exact False.elim (hi rfl)
    · exact v.trans_eq q.symm
  · obtain ⟨p,q⟩ := cz z
    have u := h.z.low z z.property
    have v := u.trans_eq (h.z.eq z)
    refine ⟨p.trans ((h.z.eq z).trans q.symm),?_⟩
    intro i hi
    fin_cases i
    · exact u.trans_eq p.symm
    · exact v.trans_eq q.symm
    · exact False.elim (hi rfl)

/-- The usual finite simple-graph threshold implies the incidence version
used in the array construction, even in the presence of isolated vertices. -/
theorem convertThreshold {N₀ : ℕ} {δ : ℝ} (available : SimpleThreshold δ N₀) :
    AtDensity δ N₀ := by
  intro X Y Z _ _ _ G a b c D ha hb hn hd h
  have sizes (i : Fin 3) : num (fun v : Vert a b c => side v = i) = num c := by
    rw [sumNum]
    fin_cases i <;> simp [side,num_subtype,ha,hb]
  have low (v : Vert a b c) (i) (hi : i ≠ side v) : (1-δ) * num c ≤ (deg G v i : ℝ) :=
    hd.trans (Nat.cast_le.mpr ((degrees h v).2 i hi))
  obtain ⟨_,cl,sep,cover⟩ := available (simple G a b c) side (num c) hn
    (proper G a b c) (fun v => (degrees h v).1) sizes low
  exact decode h cl sep cover
end Adapter
end RotaSmallExcess
