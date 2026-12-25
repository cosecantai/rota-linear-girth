module
public import RotaSmallExcess.Slots
public import Mathlib.Data.Fintype.Powerset

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

variable {Y Z : Type} [Fintype Y] [Fintype Z] {M : Matroid Z} {B : Y → Z → Prop}
  {A : Y → Finset Z} {p : Z → Prop}

def entry (A : Y → Finset Z) (j : Y) (z : Z) := z ∈ A j

structure Family (M : Matroid Z) (B : Y → Z → Prop) (A : Y → Finset Z) : Prop where
  base : ∀ j, M.IsBase (A j : Set Z)
  same : ∀ z, freq (entry A) z = freq B z

omit [Fintype Y] [Fintype Z] in
private theorem sum_exchange (w : Z → ℚ) {S F G : Finset Z}
    (hf : F ⊆ S) (hg : G.card = F.card) (ha : M.IsBase (S : Set Z))
    (hd : M.IsBase (↑((S \ F) ∪ G) : Set Z)) :
    (∑ z ∈ (S \ F) ∪ G, w z) + (∑ z ∈ F, w z) =
      (∑ z ∈ S, w z) + (∑ z ∈ G, w z) := by
  have hcard := hd.encard_eq_encard_of_isBase ha
  rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard] at hcard
  have dis : Disjoint (S \ F) G := by
    apply card_union_eq_card_add_card.mp
    rw [hg,card_sdiff_add_card_eq_card hf]
    exact_mod_cast hcard
  rw [sum_union dis]
  have e := sum_sdiff hf (f := w)
  linarith

omit [Fintype Z] in
private theorem pairDiff {a b : Y} {f g : Y → ℚ} (hne : a ≠ b)
    (same : ∀ j, j ≠ a → j ≠ b → f j = g j) :
    (∑ j, f j) - (∑ j, g j) = f a - g a + (f b - g b) := by
  rw [← sum_sub_distrib]
  have h : ({a,b} : Finset Y) ⊆ univ := subset_univ _
  rw [← sum_subset h]
  · simp [hne]; ring
  · intro j _ hj
    simp only [mem_insert,mem_singleton,not_or] at hj
    exact sub_eq_zero.mpr (same j hj.1 hj.2)

omit [Fintype Z] in
private theorem freqSum (A : Y → Finset Z) (x : Z) :
    (freq (entry A) x : ℚ) = ∑ j, ∑ z ∈ A j, if z = x then (1:ℚ) else 0 := by
  rw [freq,num_sum,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  by_cases hx : x ∈ A j <;> simp [entry,hx]

structure Trade (A D : Y → Finset Z) (a b : Y) (F G : Finset Z) : Prop where
  left : D a = (A a \ F) ∪ G
  right : D b = (A b \ G) ∪ F
  other : ∀ j, j ≠ a → j ≠ b → D j = A j
  give : F ⊆ A a
  take : G ⊆ A b
  size : G.card = F.card
  law : ∀ w : Z → ℚ,
    (∑ z ∈ D a, w z) + (∑ z ∈ F, w z) = (∑ z ∈ A a, w z) + (∑ z ∈ G, w z) ∧
    (∑ z ∈ D b, w z) + (∑ z ∈ G, w z) = (∑ z ∈ A b, w z) + (∑ z ∈ F, w z)

omit [Fintype Z] in
theorem Family.trade (fam : Family M B A) {a b : Y} (hne : a ≠ b)
    {F : Finset Z} (hf : F ⊆ A a) :
    ∃ D G, Family M B D ∧ Trade A D a b F G := by
  obtain ⟨G,hg,ha,hb,eq⟩ := multipleExchange M (A a) (A b) F (fam.base _) (fam.base _) hf
  let D (j : Y) := if j = a then (A a \ F) ∪ G else if j = b then (A b \ G) ∪ F else A j
  have t : Trade A D a b F G := by
    refine ⟨by simp [D],by simp [D,hne.symm],by intros; simp_all only [D,↓reduceIte],
      hf,hg,eq,?_⟩
    intro w
    simp only [D,hne.symm,↓reduceIte]
    exact ⟨sum_exchange w hf eq (fam.base _) ha, sum_exchange w hg eq.symm (fam.base _) hb⟩
  refine ⟨D,G,⟨?_,?_⟩,t⟩
  · intro j
    unfold D; split; exact ha; split; exact hb; exact fam.base _
  · intro x
    rw [←fam.same, ←Nat.cast_inj (R := ℚ),freqSum,freqSum]
    let f (z : Z) : ℚ := if z = x then 1 else 0
    obtain ⟨l,r⟩ := t.law f
    apply sub_eq_zero.mp
    rw [pairDiff hne (by intro j h1 h2; rw [t.other j h1 h2])]
    dsimp only [f] at l r
    linarith

omit [Fintype Z] in
private theorem pack (S : Finset Z) (w : Z → ℚ) (cap : ∀ z, w z ≤ 1/8)
    {t : ℚ} (ht : 0 ≤ t) (high : t < ∑ z ∈ S, w z) :
    ∃ F ⊆ S, t < (∑ z ∈ F, w z) ∧ (∑ z ∈ F, w z) ≤ t+1/8 := by
  obtain ⟨F,hF,hmin⟩ := exists_min_image
    (S.powerset.filter fun F => t < (∑ z ∈ F, w z)) card
    ⟨S,mem_filter.mpr ⟨mem_powerset.mpr (by rfl),high⟩⟩
  obtain ⟨hf,gt⟩ := mem_filter.mp hF
  have sub := mem_powerset.mp hf
  have ne : F.Nonempty := by
    by_contra! he; rw [he,sum_empty] at gt; linarith
  obtain ⟨x,hx⟩ := ne
  have small : (∑ z ∈ F.erase x, w z) ≤ t := by
    by_contra! h
    exact (Nat.not_le_of_lt (card_erase_lt_of_mem hx)) (hmin _ (mem_filter.mpr
      ⟨mem_powerset.mpr ((erase_subset _ _).trans sub),h⟩))
  exact ⟨F,sub,gt,by rw [← sum_erase_add _ _ hx]; linarith [cap x]⟩

omit [Fintype Z] in
/-- A quadratic potential suffices in place of the paper's lexicographic order. -/
private theorem balancedPair (fam : Family M B A) (w : Z → ℚ)
    (pos : ∀ z, 0 ≤ w z) (cap : ∀ z, w z ≤ 1/8)
    (minimal : ∀ D, Family M B D →
      (∑ j, (∑ z ∈ A j, w z)^2) ≤ ∑ j, (∑ z ∈ D j, w z)^2)
    (a b : Y) :
    (∑ z ∈ A a, w z) ≤ 2*(∑ z ∈ A b, w z)+1/8 := by
  by_contra! bad
  have nonneg : 0 ≤ ∑ z ∈ A b, w z := sum_nonneg (fun z _ => pos z)
  have hne : a ≠ b := by rintro rfl; linarith
  obtain ⟨F,hf,gt,le⟩ := pack (A a) w cap nonneg (by linarith)
  obtain ⟨D,G,good,t⟩ := fam.trade hne hf
  obtain ⟨l,r⟩ := t.law w
  have ge : 0 ≤ ∑ z ∈ G, w z := sum_nonneg (fun z _ => pos z)
  have ub : (∑ z ∈ G, w z) ≤ ∑ z ∈ A b, w z :=
    sum_le_sum_of_subset_of_nonneg t.take (fun z _ _ => pos z)
  have low₁ : (∑ z ∈ D a, w z) < ∑ z ∈ A a, w z := by linarith
  have low₂ : (∑ z ∈ D b, w z) < ∑ z ∈ A a, w z := by linarith
  have energy := sub_nonneg.mpr (minimal D good)
  rw [pairDiff hne (by intro j h₁ h₂; rw [t.other j h₁ h₂])] at energy
  have cons : (∑ z ∈ A b, w z) =
      (∑ z ∈ D a, w z) + (∑ z ∈ D b, w z) - (∑ z ∈ A a, w z) := by linarith
  rw [cons] at energy
  nlinarith only [energy,mul_pos (sub_pos.mpr low₁) (sub_pos.mpr low₂)]

noncomputable def mass (B : Y → Z → Prop) (p : Z → Prop) (z : Z) : ℚ :=
  if p z then weight B z else 0

omit [Fintype Z] in
theorem massBounds (B : Y → Z → Prop) (p : Z → Prop) (z : Z) :
    0 ≤ mass B p z ∧ mass B p z ≤ 1/8 := by
  by_cases hp : p z
  · simp only [mass,hp,↓reduceIte]
    refine ⟨(weight_pos _ _).le,?_⟩
    unfold weight; exact one_div_le_one_div_of_le (by norm_num)
      (by exact_mod_cast (le_max_left 8 (freq B z)))
  · simp [mass,hp]

omit [Fintype Z] in
private theorem massContrib (B : Y → Z → Prop) (p : Z → Prop) (z : Z) :
    (freq B z : ℚ) * mass B p z ≤ bit (p z) ∧
      (p z → freq B z < 8 → (freq B z : ℚ) * mass B p z < bit (p z)) := by
  by_cases hp : p z
  · simp only [mass,hp,bit_true,Nat.cast_one,↓reduceIte,true_implies]
    by_cases low : freq B z < 8
    · simp only [weight,max_eq_left low.le,Nat.cast_ofNat]
      have h : (freq B z : ℚ) < 8 := by exact_mod_cast low
      exact ⟨by linarith,fun _ => by linarith⟩
    · rw [weight_mul (by omega)]; simp [low]
  · simp [mass,hp]

theorem Family.total (fam : Family M B A) (w : Z → ℚ) :
    (∑ j, ∑ z ∈ A j, w z) = ∑ z, freq B z * w z := by
  have e (j : Y) : ∑ z ∈ A j, w z = ∑ z, if entry A j z then w z else 0 := by
    rw [←sum_filter]
    congr 1; ext z; rw [mem_filter]; exact ⟨fun hz => ⟨mem_univ _,hz⟩,And.right⟩
  simp only [e]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  rw [←fam.same,freq,num_sum,Nat.cast_sum,sum_mul]
  apply sum_congr rfl
  intro j _
  by_cases h : entry A j z <;> simp [h]

private theorem Family.light [Nonempty Y] (fam : Family M B A) (p : Z → Prop)
    (small : 16 * num p ≤ Fintype.card Y) :
    ∃ b, (∑ z ∈ A b, mass B p z) ≤ 1/16 ∧
      ∀ z, p z → freq B z < 8 → (∑ w ∈ A b, mass B p w) < 1/16 := by
  obtain ⟨b,_,low⟩ := exists_min_image univ (fun j => ∑ z ∈ A j, mass B p z) univ_nonempty
  have h := sum_le_sum low
  rw [sum_const,card_univ,nsmul_eq_mul,fam.total] at h
  have sz : (num p : ℚ) ≤ (Fintype.card Y : ℚ) * (1/16) := by
    have h' : 16 * (num p : ℚ) ≤ Fintype.card Y := by exact_mod_cast small
    linarith
  rw [num_sum,Nat.cast_sum] at sz
  have pos : (0:ℚ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  refine ⟨b, ?_,?_⟩
  · exact le_of_mul_le_mul_left (h.trans ((sum_le_sum
      (fun z _ => (massContrib B p z).1)).trans sz)) pos
  · intro z hz h'
    exact lt_of_mul_lt_mul_left (h.trans_lt ((sum_lt_sum
      (fun w _ => (massContrib B p w).1)
      ⟨z,mem_univ _,(massContrib B p z).2 hz h'⟩).trans_le sz)) pos.le

/-- Make a target family of small total mass in every column. -/
theorem balance [Nonempty Y] (B : Y → Z → Prop) (M : Matroid Z)
    (base : ∀ j, M.IsBase {z | B j z}) (p : Z → Prop) (small : 16*num p ≤ Fintype.card Y) :
    ∃ A, Family M B A ∧ ∀ j, (∑ z ∈ A j, mass B p z) ≤ 1/4 ∧
      ∀ z, p z → freq B z < 8 → (∑ w ∈ A j, mass B p w) < 1/4 := by
  let A₀ (j : Y) := univ.filter (B j)
  have start : Family M B A₀ := by
    constructor
    · intro j; simpa [A₀] using base j
    · intro z; simp [freq,entry,A₀]
  obtain ⟨A,ha,opt⟩ := exists_min_image (univ.filter (Family M B))
    (fun D => ∑ j, (∑ z ∈ D j, mass B p z)^2) ⟨A₀,mem_filter.mpr ⟨mem_univ _,start⟩⟩
  have fam := (mem_filter.mp ha).2
  obtain ⟨b,hb,hb'⟩ := fam.light p small
  refine ⟨A,fam,fun j => ?_⟩
  have bd := balancedPair fam (mass B p) (fun z => (massBounds _ _ z).1)
    (fun z => (massBounds _ _ z).2) (fun D hd => opt D (mem_filter.mpr ⟨mem_univ _,hd⟩)) j b
  exact ⟨by linarith, fun z hz hl => by linarith [hb' z hz hl]⟩

end RotaSmallExcess
