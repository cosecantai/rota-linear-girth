module
public import RotaSmallExcess.Balance

@[expose] public section
namespace RotaSmallExcess
open Finset
open scoped Classical

variable {Y Z : Type} [Fintype Y] [Fintype Z] {M : Matroid Z} {B : Y → Z → Prop}
  {A : Y → Finset Z} {p : Z → Prop} {r : Z → Y}

private def tag (B : Y → Z → Prop) (p : Z → Prop) (z : Z) : Prop :=
  p z ∧ freq B z < 8

private noncomputable def charge (B : Y → Z → Prop) (p : Z → Prop) (z : Z) : ℚ :=
  if heavy B p z then weight B z else 0

private def reserved (B : Y → Z → Prop) (p : Z → Prop) (r : Z → Y) (j : Y) : Prop :=
  ∃ z, heavy B p z ∧ r z = j

private def tagged (B : Y → Z → Prop) (p : Z → Prop) (A : Y → Finset Z) (j : Y) : Prop :=
  ∃ z, tag B p z ∧ z ∈ A j

private def conflict (B : Y → Z → Prop) (p : Z → Prop) (r : Z → Y)
    (A : Y → Finset Z) (j : Y) : Prop := reserved B p r j ∧ tagged B p A j

private structure Protected (B : Y → Z → Prop) (p : Z → Prop) (r : Z → Y)
    (A : Y → Finset Z) : Prop where
  good : ∀ j, (∑ z ∈ A j, charge B p z) ≤ 1/4
  safe : ∀ j, reserved B p r j → (∑ z ∈ A j, mass B p z) ≤ 1/4
  one : ∀ j z w, z ∈ A j → w ∈ A j → tag B p z → tag B p w → z = w
  present : ∀ z, heavy B p z → z ∈ A (r z)
  unique : ∀ z w, heavy B p z → heavy B p w → r z = r w → z = w

omit [Fintype Z] in
private theorem chargeBounds (B : Y → Z → Prop) (p : Z → Prop) (z : Z) :
    0 ≤ charge B p z ∧ charge B p z ≤ mass B p z := by
  by_cases h : heavy B p z
  · simp [charge,mass,h,h.1,(weight_pos B z).le]
  · simp [charge,h,(massBounds B p z).1]

omit [Fintype Z] in
private theorem charge_le (B : Y → Z → Prop) (p : Z → Prop) (S : Finset Z) :
    (∑ z ∈ S, charge B p z) ≤ ∑ z ∈ S, mass B p z :=
  sum_le_sum (fun z _ => (chargeBounds B p z).2)

omit [Fintype Z] in
private theorem tag_mass {z : Z} (h : tag B p z) :
    mass B p z = 1/8 ∧ charge B p z = 0 := by
  have hn : ¬heavy B p z := fun hh => h.2.not_ge hh.2
  simp [mass,h.1,weight,max_eq_left h.2.le,charge,hn]

private theorem charge_sum (B : Y → Z → Prop) (p : Z → Prop) (S : Finset Z) :
    (∑ z, if heavy B p z ∧ z ∈ S then weight B z else 0) = ∑ z ∈ S, charge B p z := by
  have h (z : Z) : (if heavy B p z ∧ z ∈ S then weight B z else 0) =
      if z ∈ S then charge B p z else 0 := by
    by_cases hz : z ∈ S <;> simp [hz,charge]
  simp only [h, ← sum_filter,filter_mem_eq_inter,univ_inter]

private theorem Family.reps [Nonempty Y] (ha : Family M B A) (p : Z → Prop)
    (bound : ∀ j, (∑ z ∈ A j, mass B p z) ≤ 1/4 ∧
      ∀ z, p z → freq B z < 8 → (∑ w ∈ A j, mass B p w) < 1/4) :
    ∃ r, Protected B p r A := by
  have good (j : Y) := (charge_le B p (A j)).trans (bound j).1
  let D := {z // heavy B p z}
  let P (z : D) (j : Y) := z.val ∈ A j
  have hl (z : D) : 1 ≤ num (P z) * weight B z.val := by
    change 1 ≤ (freq (entry A) z.val : ℚ) * weight B z.val
    rw [ha.same,weight_mul z.property.2]
  have hr (j : Y) : (∑ z : D, if P z j then weight B z.val else 0) ≤ 1 := by
    let L (z : Z) := if heavy B p z ∧ z ∈ A j then weight B z else 0
    have l : (∑ z : D, L z.val) ≤ (∑ z, L z) := by
      rw [←sum_image (f := L) (g := @Subtype.val Z (heavy B p))
        (s := univ) Subtype.val_injective.injOn]
      exact sum_le_univ_sum_of_nonneg (f := L)
        (fun z => by unfold L; split; exact (weight_pos B z).le; exact le_rfl)
    have e (z : D) : (if P z j then weight B z.val else 0) = L z.val := by
      simp [L,z.property,P]
    simp only [e]
    apply l.trans
    unfold L
    rw [charge_sum]
    exact (good j).trans (by norm_num)
  have result : ∃ f : D → Y, Function.Injective f ∧ ∀ z, P z (f z) := by
    apply weightedHall P (fun z => weight B z.val)
    · intro z; exact (weight_pos B z.val).le
    · exact hl
    · intro j
      apply le_trans _ (hr j)
      apply sum_le_sum
      intro z _
      by_cases h : P z j <;> simp [h]
  obtain ⟨f,inj,hf⟩ := result
  let r (z : Z) := if h : heavy B p z then f ⟨z,h⟩ else Classical.arbitrary Y
  refine ⟨r,good,fun j _ => (bound j).1,?_,?_,?_⟩
  · intro j z w hz hw ht hu
    by_contra hne
    have hsub : ({z,w} : Finset Z) ⊆ A j := insert_subset hz (singleton_subset_iff.mpr hw)
    have le := sum_le_sum_of_subset_of_nonneg (f := mass B p) hsub
      (fun x _ _ => (massBounds B p x).1)
    rw [sum_pair hne,(tag_mass ht).1,(tag_mass hu).1] at le
    linarith [(bound j).2 z ht.1 ht.2]
  · intro z hz; unfold r; rw [dite_eq_left hz]; exact hf ⟨z,hz⟩
  · intro z w hz hw
    unfold r
    rw [dite_eq_left hz,dite_eq_left hw]
    exact fun h => congrArg Subtype.val (inj h)

private theorem Family.free [Nonempty Y] (ha : Family M B A) (r : Z → Y)
    (small : 16 * num p ≤ Fintype.card Y) :
    ∃ j, ¬reserved B p r j ∧ ¬tagged B p A j := by
  let P (j : Y) (z : Z) := (heavy B p z ∧ r z = j) ∨ (tag B p z ∧ z ∈ A j)
  have each (z : Z) : num (fun j => P j z) ≤ 7*bit (p z) := by
    by_cases hp : p z
    · by_cases low : freq B z < 8
      · have hz : ¬heavy B p z := fun h => low.not_ge h.2
        have ht : tag B p z := ⟨hp,low⟩
        simp only [P,hz,ht,hp,bit_true,false_and,false_or,true_and]
        change freq (entry A) z ≤ _
        rw [ha.same]; omega
      · have hz : heavy B p z := ⟨hp,by omega⟩
        have ht : ¬tag B p z := fun h => low h.2
        simp only [P,hz,ht,hp,bit_true,false_and,or_false,true_and]
        rw [num_of_unique (x := r z) rfl (by intro j h; exact h.symm)]
        norm_num
    · simp [P,heavy,tag,hp]
  have le := sum_le_sum (s := univ) (fun z _ => each z)
  rw [←num_exchange P,←mul_sum,←num_sum] at le
  by_contra! bad
  have pos (j : Y) : 1 ≤ num (P j) := by
    apply num_pos.mpr
    by_cases hr : reserved B p r j
    · obtain ⟨z,hz⟩ := hr
      exact ⟨z,.inl hz⟩
    obtain ⟨z,hz⟩ := bad j hr
    exact ⟨z,.inr hz⟩
  have h := (sum_le_sum (s := univ) (fun j _ => pos j)).trans le
  simp at h
  have := Fintype.card_pos (α := Y)
  omega

private theorem improve [Nonempty Y] (fam : Family M B A) (g : Protected B p r A)
    (small : 16 * num p ≤ Fintype.card Y) (a : Y) (bad : conflict B p r A a) :
    ∃ D, Family M B D ∧ Protected B p r D ∧
      num (conflict B p r D) < num (conflict B p r A) := by
  obtain ⟨b,hb,free⟩ := fam.free r small
  have hab : a ≠ b := by rintro rfl; exact hb bad.1
  obtain ⟨x,hx,hxa⟩ := bad.2
  obtain ⟨D,G,f,t⟩ := fam.trade hab (singleton_subset_iff.mpr hxa)
  obtain ⟨y,rfl⟩ := card_eq_one.mp (t.size.trans (card_singleton x))
  have hleft : ¬tagged B p D a := by
    rintro ⟨z,hz,hza⟩
    rw [t.left] at hza
    rcases mem_union.mp hza with hm|hm
    · have e := g.one a z x (mem_sdiff.mp hm).1 hxa hz hx
      exact (mem_sdiff.mp hm).2 (mem_singleton.mpr e)
    · exact free ⟨z,hz,t.take hm⟩
  have hright (z : Z) (hz : tag B p z) (hm : z ∈ D b) : z = x := by
    rw [t.right] at hm
    rcases mem_union.mp hm with hm|hm
    · exact False.elim (free ⟨z,hz,(mem_sdiff.mp hm).1⟩)
    · exact mem_singleton.mp hm
  have sm : (∑ z ∈ D a, mass B p z) ≤ 1/4 := by
    have h := (t.law (mass B p)).1
    rw [sum_singleton,sum_singleton,(tag_mass hx).1] at h
    linarith [g.safe a bad.1,(massBounds B p y).2]
  have gd : (∑ z ∈ D b, charge B p z) ≤ 1/4 := by
    have h := (t.law (charge B p)).2
    rw [sum_singleton,sum_singleton,(tag_mass hx).2] at h
    linarith [g.good b,(chargeBounds B p y).1]
  refine ⟨D,f,⟨?_,?_,?_,?_,g.unique⟩,?_⟩
  · intro j
    by_cases ha : j = a
    · subst j; exact (charge_le B p (D a)).trans sm
    by_cases he : j = b
    · subst j; exact gd
    rw [t.other _ ha he]
    exact g.good _
  · intro j hj
    by_cases ha : j = a
    · subst j; exact sm
    rw [t.other _ ha (by rintro rfl; exact hb hj)]
    exact g.safe _ hj
  · intro j z w hz hw htz htw
    by_cases ha : j = a
    · subst j; exact False.elim (hleft ⟨z,htz,hz⟩)
    by_cases he : j = b
    · subst j; exact (hright z htz hz).trans (hright w htw hw).symm
    rw [t.other _ ha he] at hz hw
    exact g.one _ _ _ hz hw htz htw
  · intro z hz
    have hm := g.present z hz
    by_cases h : r z = a
    · rw [h] at hm ⊢
      rw [t.left]
      have hn : z ≠ x := by rintro rfl; exact hx.2.not_ge hz.2
      exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hm,fun he => hn (mem_singleton.mp he)⟩))
    rw [t.other _ h (fun he => hb ⟨z,hz,he⟩)]
    exact hm
  · have le : num (conflict B p r D) ≤ num (fun j => j ≠ a ∧ conflict B p r A j) := by
      apply num_mono
      rintro j ⟨hr,z,hz,hm⟩
      have ha : j ≠ a := by rintro rfl; exact hleft ⟨z,hz,hm⟩
      rw [t.other _ ha (by rintro rfl; exact hb hr)] at hm
      exact ⟨ha,hr,z,hz,hm⟩
    have eq := num_remove a (conflict B p r A)
    rw [show bit (conflict B p r A a) = 1 by simp [bad]] at eq
    omega
private theorem Family.ready (fam : Family M B A) (g : Protected B p r A)
    (ok : ∀ j, ¬conflict B p r A j) : Ready (entry A) p := by
  constructor
  · intro j
    have eq : load (entry A) p j = ∑ z ∈ A j, charge B p z := by
      rw [←charge_sum]
      apply sum_congr rfl
      intro z _
      simp only [weight,heavy,fam.same,entry]
      congr 1
    rw [eq]; exact g.good j
  refine ⟨r,?_,?_⟩
  · intro z hz
    exact g.present z ⟨hz.1,(fam.same z) ▸ hz.2⟩
  intro j
  let Q (z : Z) := (entry A j z ∧ p z) ∧ (freq (entry A) z < 8 ∨ r z = j)
  have cases' (z : Z) (hz : Q z) :
      tag B p z ∨ (heavy B p z ∧ r z = j) := by
    have hor := hz.2
    rw [fam.same] at hor
    by_cases h : freq B z < 8
    · exact .inl ⟨hz.1.2,h⟩
    exact .inr ⟨⟨hz.1.2,by omega⟩,hor.resolve_left h⟩
  change num Q ≤ 1
  by_cases h : 0 < num Q
  · obtain ⟨z,hz⟩ := num_pos.mp h
    refine (num_of_unique hz ?_).le
    intro w hw
    rcases cases' w hw with ht|⟨he,hr⟩ <;> rcases cases' z hz with hu|⟨hf,hs⟩
    · exact g.one j w z hw.1.1 hz.1.1 ht hu
    · exact False.elim (ok j ⟨⟨z,hf,hs⟩,w,ht,hw.1.1⟩)
    · exact False.elim (ok j ⟨⟨w,he,hr⟩,z,hu,hz.1.1⟩)
    · exact g.unique w z he hf (hr.trans hs.symm)
  · omega

/-- Eliminate tag conflicts while keeping all representative requests and
the 1/4 heavy-load bound. -/
theorem goodTargets [Nonempty Y] (B : Y → Z → Prop) (M : Matroid Z)
    (base : ∀ j, M.IsBase {z | B j z}) (p : Z → Prop) (small : 16*num p ≤ Fintype.card Y) :
    ∃ A, Family M B A ∧ Ready (entry A) p := by
  obtain ⟨A,hA,bound⟩ := balance B M base p small
  obtain ⟨r,hr⟩ := hA.reps p bound
  let S := univ.filter fun D => Family M B D ∧ Protected B p r D
  obtain ⟨D,hd,opt⟩ := exists_min_image S (fun D => num (conflict B p r D))
    ⟨A,mem_filter.mpr ⟨mem_univ _,hA,hr⟩⟩
  obtain ⟨fam,g⟩ := (mem_filter.mp hd).2
  refine ⟨D,fam,fam.ready g ?_⟩
  intro j bad
  obtain ⟨D',hd',g',lt⟩ := improve fam g small j bad
  exact lt.not_ge (opt D' (mem_filter.mpr ⟨mem_univ _,hd',g'⟩))

/-- Exceptional-label placement, Lemma 2.1, on arbitrary finite matroids. -/
theorem placement : Placement := by
  intro n Z _ M B hn base _ _ p small
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨A,fam,h⟩ := goodTargets B M base p (by simpa using small)
  obtain ⟨T,ht⟩ := placeReady h B (fun z => (fam.same z).symm)
  exact ⟨entry A,T,fam.base,fun z => (fam.same z).symm,ht⟩

/-- The 2% result reduced to the equal-part triangle decomposition
input at partite minimum degree 0.801N. -/
theorem twoPercent {E : Type*} {n N₀ : ℕ} (external : TriangleThreshold N₀)
    (M : Matroid E) (B : Fin n → Fin n → E)
    (hn : 0 < n) (large : 2*N₀ ≤ n)
    (base : ∀ i, M.IsBase (Set.range (B i))) (inj : ∀ i, Function.Injective (B i))
    (few : 50*(classes M B).ncard ≤ 51*n) :
    ∃ σ : Fin n → Equiv.Perm (Fin n),
      ∀ j, M.IsBase (Set.range (fun i => B i (σ i j))) :=
  smallExcess placement external M B hn large base inj few

end RotaSmallExcess
