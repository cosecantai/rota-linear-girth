module
public import RotaSmallExcess.Colour
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Positivity

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical
variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

theorem weightedHall (P : X → Y → Prop) (w : X → ℚ)
    (pos : ∀ x, 0 ≤ w x)
    (left : ∀ x, 1 ≤ num (P x) * w x)
    (right : ∀ j, (∑ x, if P x j then w x else 0) ≤ 1) :
    ∃ f : X → Y, Function.Injective f ∧ ∀ x, P x (f x) := by
  let A (x : X) := univ.filter (P x)
  have hall (s : Finset X) : s.card ≤ (s.biUnion A).card := by
    let t := s.biUnion A
    have first (x : X) (hx : x ∈ s) : 1 ≤ ∑ j ∈ t, if P x j then w x else 0 := by
      rw [← sum_filter, show t.filter (P x) = A x by
        ext j; simp only [A,mem_filter,mem_univ,true_and]
        exact ⟨And.right,fun h => ⟨mem_biUnion.mpr
          ⟨x,hx,mem_filter.mpr ⟨mem_univ _,h⟩⟩,h⟩⟩,sum_const,nsmul_eq_mul]
      have ha : (A x).card = num (P x) := (card_filter _ _).trans (num_sum _).symm
      rw [ha]; exact left x
    have last (j : Y) : (∑ x ∈ s, if P x j then w x else 0) ≤ 1 := by
      apply le_trans _ (right j)
      exact sum_le_sum_of_subset_of_nonneg (subset_univ s) (by
        intro x _ _; split; exact pos x; exact le_rfl)
    have h : (s.card : ℚ) ≤ t.card := by
      calc
        _ = ∑ _x ∈ s, (1 : ℚ) := by simp
        _ ≤ ∑ x ∈ s, ∑ j ∈ t, if P x j then w x else 0 := sum_le_sum first
        _ = ∑ j ∈ t, ∑ x ∈ s, if P x j then w x else 0 := sum_comm
        _ ≤ ∑ _j ∈ t, (1 : ℚ) := sum_le_sum (fun j _ => last j)
        _ = _ := by simp
    exact_mod_cast h
  obtain ⟨f,hi,hm⟩ := (all_card_le_biUnion_card_iff_existsInjective' A).mp hall
  exact ⟨f,hi,fun x => (mem_filter.mp (hm x)).2⟩

def Numbered (P : Y → Prop) (s : Y → ℕ) : Prop :=
  (∀ j, P j → 1 ≤ s j ∧ s j ≤ num P) ∧
  ∀ j k, P j → P k → s j = s k → j = k

private theorem numberAny (P : Y → Prop) : ∃ s, Numbered P s := by
  let e := Fintype.equivFinOfCardEq (num_subtype P)
  refine ⟨fun j => if h : P j then (e ⟨j,h⟩).val + 1 else 0,?_,?_⟩
  · intro j hj; simp [hj]
  · intro j k hj hk; simp [hj,hk,Fin.val_inj]

variable {P : Y → Prop} {s : Y → ℕ}

private theorem Numbered.front (h : Numbered P s) (d : ℕ) :
    num (fun j => P j ∧ s j ≤ d) ≤ d := by
  let A (j : Y) := P j ∧ s j ≤ d
  let f (j : {j // A j}) : Fin d := ⟨s j - 1,by
    have := h.1 j j.property.1
    have : s j ≤ d := j.property.2
    omega⟩
  have hi : Function.Injective f := by
    intro j k he
    have e : s j - 1 = s k - 1 := congrArg Fin.val he
    have := h.1 j j.property.1; have := h.1 k k.property.1
    exact Subtype.ext (h.2 j k j.property.1 k.property.1 (by omega))
  have bound := Fintype.card_le_of_injective f hi
  rw [num_subtype, Fintype.card_fin] at bound
  exact bound

private theorem Numbered.tail (h : Numbered P s) (d : ℕ) :
    num (fun j => P j ∧ d < s j) ≤ num P - d := by
  let A (j : Y) := P j ∧ d < s j
  let f (j : {j // A j}) : Fin (num P - d) := ⟨s j - (d+1),by
    have := h.1 j j.property.1
    have : d < s j := j.property.2
    omega⟩
  have hi : Function.Injective f := by
    intro j k he
    have e : s j - (d+1) = s k - (d+1) := congrArg Fin.val he
    have hj : d < s j := j.property.2; have hk : d < s k := k.property.2
    exact Subtype.ext (h.2 j k j.property.1 k.property.1 (by omega))
  have bound := Fintype.card_le_of_injective f hi
  rw [num_subtype, Fintype.card_fin] at bound
  exact bound

private theorem moveSlot (h : Numbered P s) {d : ℕ} (a : Y)
    (ha : P a) (ha' : d < s a) :
    ∃ t, Numbered P t ∧ t a = d+1 ∧
      ∀ j, (s j ≤ d → t j = s j) ∧ (d < s j → d < t j) := by
  let e := Equiv.swap (s a) (d+1)
  have good (j : Y) (hj : P j) : 1 ≤ e (s j) ∧ e (s j) ≤ num P := by
    have := h.1 a ha; have := h.1 j hj
    simp only [e,Equiv.swap_apply_def]; split_ifs <;> omega
  refine ⟨fun j => e (s j),⟨good,fun j k hj hk he => h.2 j k hj hk (e.injective he)⟩,?_,?_⟩
  · simp [e]
  · intro j; simp only [e,Equiv.swap_apply_def]; split_ifs <;> omega

private theorem pairSlots (h : Numbered P s) {d : ℕ} (a b : Y)
    (ha : P a) (hb : P b) (hab : a ≠ b) (ha' : d < s a) (hb' : d < s b) :
    ∃ t, Numbered P t ∧
      ∀ j, P j → (s j ≤ d → t j = s j) ∧
        (d < s j → d < t j) ∧ (t j ≤ d+2 → s j ≤ d ∨ a = j ∨ b = j) := by
  obtain ⟨t,ht,ta,st⟩ := moveSlot h a ha ha'
  have htb : d+1 < t b := by
    have := (st b).2 hb'
    have hb'' : t a ≠ t b := fun he => hab (ht.2 a b ha hb he)
    omega
  obtain ⟨u,hu,ub,tu⟩ := moveSlot ht b hb htb
  refine ⟨u,hu,?_⟩
  intro j hj
  have := st j; have := tu j
  have ua : u a = d+1 := ((tu a).1 ta.le).trans ta
  refine ⟨by omega, by omega, ?_⟩
  intro hj'
  by_cases hd : s j ≤ d
  · exact .inl hd
  right
  have : d < u j := by omega
  rcases (show u j = d+1 ∨ u j = d+2 by omega) with he | he
  · exact .inl (hu.2 _ _ ha hj (ua.trans he.symm))
  · exact .inr (hu.2 _ _ hb hj (ub.trans he.symm))

variable {C : Y → Z → Prop} {p : Z → Prop}

noncomputable def freq (C : Y → Z → Prop) (z : Z) := num fun j => C j z

noncomputable def weight (C : Y → Z → Prop) (z : Z) : ℚ :=
  1 / (max 8 (freq C z) : ℕ)

def heavy (C : Y → Z → Prop) (p : Z → Prop) (z : Z) := p z ∧ 8 ≤ freq C z

noncomputable def load (C : Y → Z → Prop) (p : Z → Prop) (j : Y) : ℚ :=
  ∑ z, if heavy C p z ∧ C j z then weight C z else 0

def Ready (C : Y → Z → Prop) (p : Z → Prop) : Prop :=
  (∀ j, load C p j ≤ 1/4) ∧
  ∃ r : Z → Y, (∀ z, heavy C p z → C (r z) z) ∧
      ∀ j, num (fun z => (C j z ∧ p z) ∧ (freq C z < 8 ∨ r z = j)) ≤ 1

private def active (C : Y → Z → Prop) (p : Z → Prop) (d : ℕ) (z : Z) :=
  heavy C p z ∧ 2*(d+1) ≤ freq C z

omit [Fintype Z] in
theorem weight_pos (C : Y → Z → Prop) (z : Z) : 0 < weight C z := by
  unfold weight; positivity

omit [Fintype Z] in
theorem weight_mul {z : Z} (h : 8 ≤ freq C z) : (freq C z : ℚ) * weight C z = 1 := by
  simp only [weight,max_eq_right h]
  have h' : (freq C z : ℚ) ≠ 0 := by exact_mod_cast (show freq C z ≠ 0 by omega)
  exact mul_one_div_cancel h'

private theorem roundHall (s : Z → Y → ℕ) (d : ℕ)
    (valid : ∀ z, Numbered (fun j => C j z) (s z))
    (budget : ∀ j, load C p j ≤ 1/4) :
    ∃ f : {z // active C p d z} × Bool → Y, Function.Injective f ∧
      ∀ a, C (f a) a.1.val ∧ d < s a.1.val (f a) := by
  let D := {z // active C p d z}
  refine weightedHall (fun a : D × Bool => fun j => C j a.1.val ∧ d < s a.1.val j)
    (fun a => 2 * weight C a.1.val) (fun a => by have := weight_pos C a.1.val; positivity) ?_ ?_
  · rintro ⟨⟨z,hz⟩,b⟩
    have ht := (valid z).front d
    have eq := num_split (fun j => C j z) (fun j => s z j ≤ d)
    simp only [not_le] at eq
    have bound : (freq C z : ℚ) ≤ 2 * num (fun j => C j z ∧ d < s z j) := by
      have : 2*(d+1) ≤ num (fun j => C j z) := hz.2
      exact_mod_cast (show freq C z ≤ 2 * num (fun j => C j z ∧ d < s z j) by
        unfold freq; omega)
    have e := mul_le_mul_of_nonneg_right bound (weight_pos C z).le
    rw [weight_mul hz.1.2] at e
    dsimp only
    linarith
  · intro j
    let L (z : Z) := if heavy C p z ∧ C j z then weight C z else 0
    have l : (∑ a : D, L a.val) ≤ load C p j := by
      rw [←sum_image (f := L) (g := @Subtype.val Z (active C p d))
        (s := univ) Subtype.val_injective.injOn]
      exact sum_le_univ_sum_of_nonneg (f := L)
        (fun z => by unfold L; split; exact (weight_pos C z).le; exact le_rfl)
    rw [Fintype.sum_prod_type]
    refine le_trans (b := 4 * ∑ a : D, L a.val) ?_ (by linarith [budget j])
    rw [mul_sum]
    apply sum_le_sum; intro a _
    rw [Fintype.sum_bool]
    dsimp only
    by_cases hj : C j a.val
    · simp only [L,a.property.1,hj,true_and,↓reduceIte]
      have := weight_pos C a.val
      split_ifs <;> linarith
    · simp [L,hj]
private def charged (C : Y → Z → Prop) (p : Z → Prop)
    (s : Z → Y → ℕ) (j : Y) (d : ℕ) (z : Z) : Prop :=
  (C j z ∧ p z) ∧ (freq C z < 8 ∨ (2*d ≤ freq C z ∧ s z j ≤ d))

private theorem roundSlots (s : Z → Y → ℕ) (d : ℕ)
    (valid : ∀ z, Numbered (fun j => C j z) (s z))
    (budget : ∀ j, load C p j ≤ 1/4)
    (old : ∀ j e, 1 ≤ e → e ≤ d → num (charged C p s j e) ≤ e/2 + 1)
    (odd : d % 2 = 1) :
    ∃ t : Z → Y → ℕ, (∀ z, Numbered (fun j => C j z) (t z)) ∧
      ∀ j e, 1 ≤ e → e ≤ d+2 → num (charged C p t j e) ≤ e/2 + 1 := by
  obtain ⟨f,inj,ok⟩ := roundHall s d valid budget
  let new (j : Y) (z : Z) := ∃ (hz : active C p d z) (b : Bool), f (⟨z,hz⟩,b) = j
  have nt (z : Z) : ∃ t : Y → ℕ, Numbered (fun j => C j z) t ∧
      ∀ j, C j z → (s z j ≤ d → t j = s z j) ∧
        (d < s z j → d < t j) ∧
        (active C p d z → t j ≤ d+2 → s z j ≤ d ∨ new j z) := by
    by_cases hz : active C p d z
    · let a := (⟨z,hz⟩ : {z // active C p d z})
      have hne : f (a,true) ≠ f (a,false) := fun h => by have := inj h; simp at this
      obtain ⟨t,ht,ht'⟩ := pairSlots (valid z) _ _ (ok (a,true)).1 (ok (a,false)).1 hne
        (ok (a,true)).2 (ok (a,false)).2
      refine ⟨t,ht,?_⟩
      intro j hj
      obtain ⟨h1,h2,h3⟩ := ht' j hj
      refine ⟨h1,h2,fun _ h => ?_⟩
      rcases h3 h with h'|h'|h'
      · exact .inl h'
      · exact .inr ⟨hz,true,h'⟩
      · exact .inr ⟨hz,false,h'⟩
    exact ⟨s z, valid z,fun _ _ => ⟨fun _ => rfl,id,fun h => (hz h).elim⟩⟩
  choose t ht aux using nt
  refine ⟨t,ht,?_⟩
  intro j e he he'
  by_cases hd : e ≤ d
  · refine le_trans (num_mono ?_) (old j e he hd)
    intro z hz
    refine ⟨hz.1,hz.2.imp_right ?_⟩
    rintro ⟨hm,hj⟩
    have := aux z j hz.1.1
    exact ⟨hm,by omega⟩
  let H := charged C p t j e
  let K := charged C p s j d
  have prev : num K ≤ d/2 + 1 := old j d (by omega) le_rfl
  have bound : num (fun z => H z ∧ ¬ K z) ≤ 1 := by
    have hit (z : Z) (hz : H z ∧ ¬ K z) : new j z := by
      have h := hz.1.1
      have hl : ¬ (freq C z < 8) := fun h' => hz.2 ⟨h,.inl h'⟩
      obtain ⟨he₁,he₂⟩ := hz.1.2.resolve_left hl
      have act : active C p d z := ⟨⟨h.2, by omega⟩, by omega⟩
      exact ((aux z j h.1).2.2 act (by omega)).resolve_left
        (fun hs => hz.2 ⟨h,.inr ⟨by omega,hs⟩⟩)
    by_cases h : 0 < num (fun z => H z ∧ ¬ K z)
    · obtain ⟨z,hz⟩ := num_pos.mp h
      obtain ⟨ha,b,hb⟩ := hit z hz
      refine (num_of_unique (p := fun z => H z ∧ ¬ K z) (x := z) hz ?_).le
      intro w hw
      obtain ⟨hc,b',hb'⟩ := hit w hw
      exact congrArg (fun a => a.1.val) (inj (hb'.trans hb.symm))
    · omega
  have := num_split H K
  have : num (fun z => H z ∧ K z) ≤ num K := num_mono fun _ => And.right
  change num H ≤ _
  omega

private theorem numberRequests (h : Ready C p) (r : ℕ) :
    ∃ s : Z → Y → ℕ, (∀ z, Numbered (fun j => C j z) (s z)) ∧
      ∀ j e, 1 ≤ e → e ≤ 2*r+1 → num (charged C p s j e) ≤ e/2 + 1 := by
  induction r with
  | zero =>
    obtain ⟨_,rep,hrep,quota⟩ := h
    have init (z : Z) : ∃ s : Y → ℕ, Numbered (fun j => C j z) s ∧
        (heavy C p z → s (rep z) = 1) := by
      obtain ⟨s,hs⟩ := numberAny (fun j => C j z)
      by_cases hz : heavy C p z
      · obtain ⟨t,ht,hr,_⟩ := moveSlot hs (d := 0) (rep z) (hrep z hz) (hs.1 _ (hrep z hz)).1
        exact ⟨t,ht,fun _ => hr⟩
      exact ⟨s,hs,fun h => (hz h).elim⟩
    choose s hs one using init
    refine ⟨s,hs,?_⟩
    intro j e he he'
    obtain rfl : e = 1 := by omega
    refine le_trans (num_mono ?_) (quota j)
    intro z hz
    refine ⟨hz.1,?_⟩
    by_cases ht : freq C z < 8
    · exact .inl ht
    have hy : heavy C p z := ⟨hz.1.2,by omega⟩
    have := ((hz.2.resolve_left ht).2).antisymm ((hs z).1 _ hz.1.1).1
    exact .inr ((hs z).2 _ _ (hrep z hy) hz.1.1 ((one z hy).trans this.symm))
  | succ r ih =>
    obtain ⟨s,hs,oc⟩ := ih
    rw [show 2*(r+1)+1 = 2*r+1+2 by omega]
    exact roundSlots s _ hs h.1 oc (by omega)

private theorem lightBound (budget : ∀ j, load C p j ≤ 1/4) (j : Y) {d : ℕ} (hd : 1 ≤ d)
    (Q : Z → Prop) (sub : ∀ z, Q z → heavy C p z ∧ C j z ∧ freq C z < 2*d) :
    2 * num Q < d := by
  by_cases h : 0 < num Q
  · obtain ⟨v,hv⟩ := num_pos.mp h
    let L (z : Z) := if heavy C p z ∧ C j z then weight C z else 0
    have le (z : Z) (hz : Q z) : (bit (Q z) : ℚ) < 2*d * L z := by
      obtain ⟨ha,hb,hc⟩ := sub z hz
      simp only [L,hz,bit_true,Nat.cast_one,ha,hb,and_self,↓reduceIte]
      rw [← weight_mul ha.2]
      exact mul_lt_mul_of_pos_right (by exact_mod_cast hc) (weight_pos _ _)
    have strict : (num Q : ℚ) < 2*d * load C p j := by
      rw [num_sum,Nat.cast_sum,load,mul_sum]
      apply sum_lt_sum
      · intro z _
        by_cases hz : Q z
        · exact (le z hz).le
        · simp only [hz,bit_false,Nat.cast_zero]
          have := weight_pos C z
          split <;> positivity
      exact ⟨v,mem_univ _,le v hv⟩
    have hh := mul_le_mul_of_nonneg_left (budget j) (show (0:ℚ) ≤ 2*d by positivity)
    exact_mod_cast (show 2*(num Q : ℚ) < d by linarith)
  · omega

/-- Construct the exceptional-label placement from a 1/4 load bound
and protected representative slots. No fractional rounding theorem is needed. -/
theorem placeReady (h : Ready C p) (B : X → Z → Prop)
    (same : ∀ z, num (fun i => B i z) = num (fun j => C j z)) :
    ∃ T, Placed B C p T := by
  obtain ⟨s,hs,oc⟩ := numberRequests h (Fintype.card Y)
  apply colourRequests B C p same s (fun z j k hj hk _ => (hs z).2 _ _ hj hk)
  intro z j hj _
  let d := s z j
  let Q (w : Z) := (C j w ∧ p w) ∧ s w j ≤ d
  let H := charged C p s j d
  have hd : 1 ≤ d ∧ d ≤ freq C z := (hs z).1 j hj
  have hu : freq C z ≤ Fintype.card Y := num_bound _
  have low : 2*num (fun w => Q w ∧ ¬H w) < d := by
    apply lightBound h.1 j hd.1
    intro w hw
    have hm : ¬freq C w < 8 := fun h' => hw.2 ⟨hw.1.1,.inl h'⟩
    have hm' : ¬2*d ≤ freq C w := fun h' => hw.2 ⟨hw.1.1,.inr ⟨h',hw.1.2⟩⟩
    exact ⟨⟨hw.1.1.2,by omega⟩,hw.1.1.1,by omega⟩
  have high : num (fun w => Q w ∧ H w) ≤ d/2+1 :=
    (num_mono (fun _ => And.right)).trans (oc j d hd.1 (by omega))
  have eq := num_split Q H
  have bound : num Q ≤ d := by omega
  rw [same]
  exact (Nat.add_le_add ((hs z).tail d) bound).trans_eq (Nat.sub_add_cancel hd.2)

end RotaSmallExcess
