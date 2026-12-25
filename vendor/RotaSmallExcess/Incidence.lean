module
public import RotaSmallExcess.Main

public section
namespace RotaSmallExcess
open Finset
open scoped Classical

variable {X Y Z : Type*}

/-- Number of true incidences of one face of a finite array. -/
noncomputable def num [Fintype X] (p : X → Prop) : ℕ := (univ.filter p).card

@[expose] noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem bit_true : bit True = 1 := by simp [bit]
@[simp] theorem bit_false : bit False = 0 := by simp [bit]
theorem bit_le (p : Prop) : bit p ≤ 1 := by unfold bit; split <;> omega

section
variable [Fintype X] [Fintype Y] [Fintype Z]

theorem num_sum (p : X → Prop) : num p = ∑ x, bit (p x) := card_filter p univ

@[simp] theorem num_zero : num (fun _ : X => False) = 0 := by simp [num]
@[simp] theorem num_one : num (fun _ : X => True) = Fintype.card X := by simp [num]
theorem num_bound (p : X → Prop) : num p ≤ Fintype.card X := card_le_univ _
theorem num_ext {p q : X → Prop} (h : ∀ x, p x ↔ q x) : num p = num q := by
  rw [show p = q from funext fun x => propext (h x)]
theorem num_mono {p q : X → Prop} (h : ∀ x, p x → q x) : num p ≤ num q :=
  card_le_card fun x hx => mem_filter.mpr ⟨mem_univ _, h x (mem_filter.mp hx).2⟩

theorem num_pos {p : X → Prop} : 0 < num p ↔ ∃ x, p x := by
  simp [num, card_pos, Finset.Nonempty]

theorem num_subtype (p : X → Prop) [DecidablePred p] :
    Fintype.card {x // p x} = num p := by
  unfold num; rw [Fintype.card_subtype]; congr 2

theorem num_singleton (x : X) (p : X → Prop) :
    num (fun t => t = x ∧ p t) = bit (p x) := by
  rw [num_sum, sum_eq_single x]
  · simp
  · intro y _ h; simp [h]
  · simp

theorem num_of_unique {p : X → Prop} {x : X} (hx : p x) (h : ∀ z, p z → z = x) : num p = 1 := by
  rw [num_ext (q := fun z => z = x ∧ p z) (fun z => ⟨fun hz => ⟨h z hz,hz⟩, And.right⟩),
    num_singleton]; simp [hx]

theorem num_not (p : X → Prop) : num (fun x => ¬p x) + num p = Fintype.card X := by
  rw [num_sum, num_sum, ← sum_add_distrib]
  have h (x : X) : bit (¬p x) + bit (p x) = 1 := by by_cases hx : p x <;> simp [hx]
  simp [h]

theorem num_union {p q : X → Prop} (h : ∀ x, p x → q x → False) :
    num (fun x => p x ∨ q x) = num p + num q := by
  rw [num_sum, num_sum, num_sum, ← sum_add_distrib]
  apply sum_congr rfl; intro x _
  by_cases hx : p x
  · have hq : ¬q x := h x hx; simp [hx,hq]
  · simp [hx]

theorem num_split (p q : X → Prop) :
    num (fun x => p x ∧ ¬q x) + num (fun x => p x ∧ q x) = num p := by
  rw [← num_union (fun x h h' => h.2 h'.2)]
  apply num_ext; intro x; tauto

theorem num_remove (x : X) (p : X → Prop) :
    num (fun t => t ≠ x ∧ p t) + bit (p x) = num p := by
  rw [← num_singleton, ← num_union (fun t h h' => h.1 h'.1)]
  apply num_ext; intro t; tauto

theorem num_exchange (p : X → Y → Prop) :
    ∑ x, num (p x) = ∑ y, num fun x => p x y := by
  simp only [num_sum]
  exact sum_comm

theorem num_type (p q : X → Prop) :
    num (fun x : {x // p x} => q x) = num (fun x => p x ∧ q x) := by
  rw [← num_subtype, ← num_subtype]
  exact Fintype.card_congr
    ⟨fun x => ⟨x.val.val,x.val.property,x.property⟩, fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩,
      fun _ => rfl, fun _ => rfl⟩

theorem num_degree (p q : X → Prop) {k : ℕ}
    (h : Fintype.card X ≤ num q + k) :
    Fintype.card {x // p x} ≤ num (fun x : {x // p x} => q x) + k := by
  rw [num_subtype, num_type]
  have := num_mono (p := fun x => p x ∧ ¬ q x) (q := fun x => ¬ q x) (fun _ => And.right)
  have := num_not q
  have := num_split p q
  omega
theorem num_uniq {p : X → Prop} (h : num p = 1) : ∃! x, p x := by
  obtain ⟨x,hx⟩ := card_eq_one.mp h
  have H (y : X) : p y ↔ y = x := by
    have hm := congrArg (fun t : Finset X => y ∈ t) hx
    simpa using hm
  exact ⟨x,(H x).2 rfl, fun y => (H y).1⟩

/-- A matching of the prescribed row and column requests, using only available edges. -/
structure Matches (r : X → Prop) (c : Y → Prop) (A m : X → Y → Prop) : Prop where
  inside : ∀ i j, m i j → A i j
  row : ∀ i, num (m i) = bit (r i)
  col : ∀ j, num (fun i => m i j) = bit (c j)

theorem matching {r : X → Prop} {c : Y → Prop} {A : X → Y → Prop} {k : ℕ}
    (size : num r = num c)
    (left : ∀ i, r i → Fintype.card Y ≤ num (A i) + k)
    (right : ∀ j, c j → Fintype.card X ≤ num (fun i => A i j) + k)
    (large : 2*k ≤ num r) : ∃ m, Matches r c A m := by
  let R := {i // r i}
  let C := {j // c j}
  let B (i : R) := univ.filter fun j : C => A i j
  let D (j : C) := univ.filter fun i : R => A i j
  have hR : Fintype.card R = num r := num_subtype _
  have hC : Fintype.card C = num c := num_subtype _
  obtain ⟨f,hf,hA⟩ := denseMatching B D (by simp [B,D]) (by omega)
    (fun i => by
      have h : Fintype.card C ≤ (B i).card + k := num_degree c (A i) (left i i.property)
      omega)
    (fun j => by
      have h : Fintype.card R ≤ (D j).card + k :=
        num_degree r (fun i => A i j) (right j j.property)
      omega)
  let m (i : X) (j : Y) := ∃ a : R, a.val = i ∧ (f a).val = j
  refine ⟨m,?_,?_,?_⟩
  · rintro i j ⟨a,rfl,rfl⟩
    exact (mem_filter.mp (hA a)).2
  · intro i
    by_cases hi : r i
    · simp only [hi,bit_true]
      refine num_of_unique (x := (f ⟨i,hi⟩).val) ⟨⟨i,hi⟩,rfl,rfl⟩ ?_
      rintro j ⟨a,ha,rfl⟩
      rw [show a = (⟨i,hi⟩ : R) from Subtype.ext ha]
    · have hn (j : Y) : ¬ m i j := by rintro ⟨a,rfl,_⟩; exact hi a.property
      simp [hi,num,hn]
  · intro j
    by_cases hj : c j
    · simp only [hj,bit_true]
      obtain ⟨a,ha⟩ := hf.2 ⟨j,hj⟩
      refine num_of_unique (x := a.val) ⟨a,rfl,congrArg Subtype.val ha⟩ ?_
      rintro i ⟨b,rfl,hb⟩
      rw [hf.1 (show f b = f a by rw [ha]; exact Subtype.ext hb)]
    · have hn (i : X) : ¬ m i j := by rintro ⟨a,_,rfl⟩; exact hj (f a).property
      simp [hj,hn]

end
end RotaSmallExcess
